import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38866 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3359023) (lf 945847186716147732) (lf 2113570)) (node (lf 101716168319113) (lf 7822239221555506102288) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 9150404808059149271080) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105565) (lf 111061479538708) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3490145) (lf 137447141654554) (lf 43433863667727)) (node (lf 11879653521) (lf 8043618169236979400728) (lf 11879653521) (lf 11879653521)) (node (lf 7449731087) (lf 7822347324439237607470) (lf 7449731087) (lf 7449731087)) (node (lf 2007157) (lf 17248436274) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 1080943082922598416) (lf 137455329034356) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 6862999529118679597084) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206611) (lf 9371864833728054919240) (lf 134705007206611) (lf 134705007206611)) (node (lf 139654890217658) (lf 6567680476157833232392) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 34636696838159) (lf 963880277192015907) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 8043564129339985739806) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 882794046778015752) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211529) (lf 801718802353127438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972293469110281) (lf 3350935) (lf 1098989367538040852) (lf 1188972293469110281)) (node (lf 130304007577765) (lf 9298122862643030704144) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 7896134297435675148328) (lf 120410416455883) (lf 120410416455883)) (node (lf 197920146980936) (lf 1062938032812687382) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 9002956954059747770404) (lf 7600770206283894702214)) (node (lf 102266796662930) (lf 9298113859841822457880) (lf 102266796662930) (lf 102266796662930)) (node (lf 7583965261) (lf 9372080992216517935150) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 2105454) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7896026205551489900690) (lf 1116976278524944408) (lf 1062960570116702282) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 8043618171436002656284) (lf 12416639129) (lf 12416639129)) (node (lf 7986667543) (lf 9298086866831360507980) (lf 7986667543) (lf 7986667543)) (node (lf 139105067180253) (lf 90169080578056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270365) (lf 1080981565829988387) (lf 270365) (lf 270365)) (node (lf 516145) (lf 7527109338470707314718) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1157507577001721868) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 1107963581577773070) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652559497) (lf 3227975) (lf 115458787917846) (lf 900812294652559497)) (node (lf 61026049777679) (lf 6198817661073102192664) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468997) (lf 8855220876281263800364) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 10805428250) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82209907429036952849072136) (lf 3277175) (lf 115460666966066) (lf 82209907429036952849072136)) (node (lf 134702859460787) (lf 7600770212876601507868) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 7822347328837284118582) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114783927) (lf 1107993271278157892) (lf 17114783927) (lf 17114783927))) (node (node (lf 972878685320454294) (lf 954849988058570782) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 104466222637234) (lf 8855364982673246896156) (lf 104466222637234) (lf 104466222637234)) (node (lf 5973401673) (lf 9298239990318203011150) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889919) (lf 8707664918298619166728) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 98967590600869) (lf 7895891089861657165840) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 7822347315643144585246) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 141296773791758) (lf 8523604059) (lf 8523604059)) (node (lf 3522841) (lf 9530359822) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293049483) (lf 3277139) (lf 882795691481792538) (lf 95118293049483)) (node (lf 3288719401) (lf 9297915701458217795608) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323533) (lf 9372080991117006307372) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 17248337958) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161436819) (lf 3473789) (lf 134153975529546) (lf 14161436819)) (node (lf 65424633159703) (lf 9297915703657241051164) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369429) (lf 9371864826031473524794) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 129751030022252) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069837) (lf 1135001672419213347) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 9372080982320913285148) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 9372026973210245202010) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 107761535320076) (lf 3219847) (lf 3219847))) (node (node (lf 819750800968704134) (lf 7822131135164449013776) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13691846853) (lf 9372026940224896368670) (lf 13691846853) (lf 13691846853)) (node (lf 14966972575) (lf 78072707817486) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 882787994900283412) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 9799024774) (lf 3522863) (lf 13556596756) (lf 9799024774)) (node (lf 828755251310133384) (lf 7527172381168909221904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118760746287240) (lf 8043618178033072422952) (lf 118760746287240) (lf 118760746287240)) (node (lf 1777825) (lf 135250735710228) (lf 1777825) (lf 1777825))) (node (node (lf 1216014783430770703) (lf 3195235) (lf 107763145932836) (lf 1216014783430770703)) (node (lf 32439284441139) (lf 7896107267041817853976) (lf 32439284441139) (lf 32439284441139)) (node (lf 122059751022794) (lf 9298086850338686091310) (lf 122059751022794) (lf 122059751022794)) (node (lf 68727329169461) (lf 13556596769) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 711652306357305368) (lf 8707773027779420438578) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 9371756723147742019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 9371873840927309676616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654822838458) (lf 738665108095533064) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 86441664369572614550798358) (lf 1080976068271767587) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 6862999530218191224862) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 945830697196208136) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326217) (lf 1098956382188765198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205152083657228297) (lf 3473729) (lf 1126015363751493652) (lf 9740205152083657228297)) (node (lf 130303739076749) (lf 5829873772398985314328) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860593524939) (lf 9371873823335123632168) (lf 119860593524939) (lf 119860593524939)) (node (lf 7449976939) (lf 1157560354231730198) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574514024582) (lf 3309935) (lf 115459861659686) (lf 7600842271574514024582)) (node (lf 29140480991253) (lf 9371909843336049639448) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 9371864822732938641460) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 16509747233) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253401) (lf 810733698323603484) (lf 9224471026222716846154) (lf 1253401)) (node (lf 16711622837) (lf 9371783744745506291740) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 9372081008709192351820) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872513900345131196) (lf 747672312316477448) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319069) (lf 1135039055815114787) (lf 1319069) (lf 1319069)) (node (lf 1056825) (lf 8043618172535514284062) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 9396297740) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 738668411596603406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 111060205011083) (lf 3162443) (lf 135249997512726) (lf 111060205011083)) (node (lf 91277957943850287122137102) (lf 6862900447727854010392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 9371765739143089799212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 141303753916442) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697059469) (lf 3424633) (lf 135251876560946) (lf 114908697059469)) (node (lf 846777897163571364) (lf 8855148809891132719132) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 185823505596499) (lf 7896161326730020814902) (lf 185823505596499) (lf 185823505596499)) (node (lf 2039929) (lf 111061479833674) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 1134993975837745182) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451571470514) (lf 8855392004271011168284) (lf 137451571470514) (lf 137451571470514)) (node (lf 8120901717) (lf 8855401042256591503444) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 1107960283043577864) (lf 2105473) (lf 2105473))) (node (node (lf 12081004709) (lf 6198808649475800924176) (lf 12081004709) (lf 12081004709)) (node (lf 2105521) (lf 9150512888952648220702) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 738678859104550926) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 7231925395697705566222) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112710479126669) (lf 3391829) (lf 13556596762) (lf 112710479126669)) (node (lf 3288702993) (lf 7822203197156533583896) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 7600896323561772761134) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438094895) (lf 1157540564095877158) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 3383707) (lf 14093762642) (lf 46732801155093)) (node (lf 101717107957911) (lf 7822194192156302082076) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 9371873833230728282170) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732002875) (lf 134151224066158) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 103364831715468) (lf 1080959575597105187) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685058221) (lf 7895963155152276619294) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 88520082333708) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 9396142092) (lf 3285391) (lf 3285391))) (node (node (lf 2751782921) (lf 6420223621556246741008) (lf 2751782921) (lf 2751782921)) (node (lf 179226167328840) (lf 7527055300772736909352) (lf 179226167328840) (lf 179226167328840)) (node (lf 761945) (lf 1157559254183215118) (lf 761945) (lf 761945)) (node (lf 3326245) (lf 1107967979624251412) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 10134610055) (lf 3309875) (lf 16375513108) (lf 10134610055)) (node (lf 59926672416805) (lf 8043681215233716191248) (lf 59926672416805) (lf 59926672416805)) (node (lf 50033081294923) (lf 7600959370658021179432) (lf 50033081294923) (lf 50033081294923)) (node (lf 876579) (lf 1157516373765963798) (lf 876579) (lf 876579))) (node (node (lf 113809185431687) (lf 3342691) (lf 11006754852) (lf 113809185431687)) (node (lf 102816619602099) (lf 9371864807339775852568) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059751022734) (lf 9371900848231422787630) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104933028053) (lf 14094180434) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171548823) (lf 819738698689306648) (lf 8707809056576439468082) (lf 118208171548823)) (node (lf 8120639543) (lf 7896026204447548293148) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269653364932) (lf 8855401035659521736776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658419804) (lf 74774172827656) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218043535) (lf 1117005965339246627) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 6863008537417445982238) (lf 17114325179) (lf 17114325179)) (node (lf 1126020867820241098) (lf 141296371875848) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293453) (lf 82472901722126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 882787994900316182) (lf 92919001391241)) (node (lf 1062946280693858444) (lf 6862891440528599253016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119860593516682) (lf 9150548923247225389096) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449960523) (lf 141298384551962) (lf 7449960523) (lf 7449960523))) (node (node (lf 44531361898509) (lf 3506545) (lf 135251071254566) (lf 44531361898509)) (node (lf 33538661720085) (lf 6198817663272125448220) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 9372026952319524274228) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 16778535034) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210772) (lf 1080949679992365084) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 8043681221830785957916) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101266) (lf 9150548944137946316878) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2089087) (lf 115457848393736) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 1564857) (lf 9371783745845017919518) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 945844441829752844) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 7453232281387094294542) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217707533) (lf 3293515) (lf 8707745990788493377558) (lf 42334217707533)) (node (lf 855780697969049742) (lf 7895918115857467949080) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849541) (lf 9371864818334892130348) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554573168844) (lf 17248321572) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 114910844559501) (lf 3187075) (lf 129755526299716) (lf 114910844559501)) (node (lf 1098981675319574692) (lf 6420223628153316507676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120410953375891) (lf 9150666024534118629430) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 1107996569813041226) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1270064574955225115) (lf 927833887449874467) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124061) (lf 9298122869240100470812) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 9298239993616737894484) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 9395404812) (lf 1056881) (lf 1056881))) (node (node (lf 1324087979945549858) (lf 7600761199080276983824) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 46734412161093) (lf 8043744273325080887326) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 10805690382) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 9076599803072016171022) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918820095555379338) (lf 3424599) (lf 16375513114) (lf 918820095555379338)) (node (lf 7583703057) (lf 7896017195049270280216) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 9297996778346138517550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 1098969579348983846) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553180693) (lf 3539327) (lf 15838593132) (lf 10182981059645553180693)) (node (lf 105015642841255) (lf 9371720694350722990108) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995510293) (lf 9150566947541339553850) (lf 51132995510293) (lf 51132995510293)) (node (lf 13946306041455445885018) (lf 137449758998638) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 990895282853224588) (lf 900819985864507427) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091053) (lf 8043555122140730982430) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 137449759055994) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 7748434228663000907788) (lf 3350935) (lf 3350935))) (node (node (lf 3825541129) (lf 6420241635954756255760) (lf 3825541129) (lf 3825541129)) (node (lf 21878194254) (lf 8855220874082240544808) (lf 21878194254) (lf 21878194254)) (node (lf 106390194915959185433296928) (lf 17247191060) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 107756703137812) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 22541666230281) (lf 3359031) (lf 1107983372787269652) (lf 22541666230281)) (node (lf 11068316686594672459788) (lf 7822347307946563190800) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486237360290627659) (lf 8855337967672552390696) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121098313) (lf 801729254424723478) (lf 8121098313) (lf 8121098313))) (node (node (lf 96217938911371) (lf 3309929) (lf 7231925407792333471780) (lf 96217938911371)) (node (lf 837769598330101906) (lf 9298086838244058185752) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436465225) (lf 9371909855430677545006) (lf 5436465225) (lf 5436465225)) (node (lf 138555110105300) (lf 15839010924) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118209782210711) (lf 954846689523687448) (lf 1125997771565678642) (lf 118209782210711)) (node (lf 8120639529) (lf 7379535384781250838556) (lf 8120639529) (lf 8120639529)) (node (lf 7986667603) (lf 9298239987019668127816) (lf 7986667603) (lf 7986667603)) (node (lf 114852675792886373586534460) (lf 7748308125674411048968) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581619609742) (lf 1080980466318344227) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 8043600158137004769310) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1157503178955145228) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 675618016813301774) (lf 3375377) (lf 3375377)))) (node (node (node (lf 756688309946753158) (lf 3293509) (lf 91269531746326) (lf 756688309946753158)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 9298239969427482083368) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 107762944606234) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361882121) (lf 3309941) (lf 9002956955159259398182) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 6715326497336932417564) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 8855337975369133785142) (lf 16174948553) (lf 16174948553)) (node (lf 16712130775) (lf 1157562555134066738) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307280507017) (lf 810734797835231262) (lf 119307280507017) (lf 119307280507017)) (node (lf 67623924949019) (lf 8043699236229295472668) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568621101206) (lf 9150566958536455831630) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 115457138711704186634616894) (lf 135249057988616) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315075283132653602) (lf 6715299469142098378768) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548473) (lf 8043681222930297585694) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 1157559254048997388) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 107761669537806) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1207006484530167821) (lf 3490125) (lf 7748542320551616135190) (lf 1207006484530167821)) (node (lf 855780697969049742) (lf 9371657641756916432920) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 8855401020266358947884) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399170220) (lf 1157562554194542628) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 137452107808836) (lf 7674638256168252850312)) (node (lf 34638307680295) (lf 7600815248872875294748) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130453138) (lf 7527172404258653405242) (lf 119861130453138) (lf 119861130453138)) (node (lf 1153058410315284664) (lf 141301337931858) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944730714125) (lf 1116985074618007587) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 9298140883638609985564) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 9298239994716249522262) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 9395453964) (lf 2105585) (lf 2105585))) (node (node (lf 12282306727) (lf 6198817656675055681552) (lf 12282306727) (lf 12282306727)) (node (lf 178126521466949) (lf 9150566932148176764958) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038159) (lf 882794047180668942) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 1098956382189502478) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1171471) (lf 3375457) (lf 945853783786012698) (lf 1171471)) (node (lf 16174686383) (lf 7896026202248525037592) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 7896107279136445759534) (lf 6375989323) (lf 6375989323)) (node (lf 140753663525072) (lf 1157562554328760358) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 30238650343447) (lf 774698303698001936) (lf 16375513198) (lf 30238650343447)) (node (lf 135801968418983) (lf 7895990175650529263644) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400518164) (lf 9372026955618059157562) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204713140411) (lf 76974940848136) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 52228882915351) (lf 1116992771199516707) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 7379481342685233922078) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 725162012505718792) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 675618010907705358) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 7600842263873569800208) (lf 92919941079177) (lf 92919941079177)) (node (lf 729161) (lf 7379517376979811090472) (lf 729161) (lf 729161)) (node (lf 2105567) (lf 1318932) (lf 2105567) (lf 2105567)) (node (lf 3424553) (lf 1098968476816801812) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1138823) (lf 3408175) (lf 1098969576328445972) (lf 1138823)) (node (lf 6789194545579406164104) (lf 9297978747454954586128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502109321) (lf 9297978760649094119464) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810593) (lf 129753177489428) (lf 1810593) (lf 1810593))) (node (node (lf 1215997190170869775) (lf 3514795) (lf 91270471270436) (lf 1215997190170869775)) (node (lf 16174686377) (lf 7527172385566955733016) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330831) (lf 7896134300734210031662) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727597867093) (lf 13153894433) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047977422454807) (lf 1116971880478433296) (lf 137455463252086) (lf 1252047977422454807)) (node (lf 7010591510958326464662) (lf 7822230220953321111580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 7822347338732888768584) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144052860663316666) (lf 639585921259388936) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431767) (lf 1080973869248479267) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341879) (lf 9297942726354516951070) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 1157532865501102088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 882783596853755918) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188989885655154697) (lf 3375425) (lf 1107996566926999572) (lf 1188989885655154697)) (node (lf 130304007577741) (lf 9298239956233342550032) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455051) (lf 8855364989270316662824) (lf 113813212455051) (lf 113813212455051)) (node (lf 197920146980904) (lf 88520753266710) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 7600842263877932630150) (lf 3211631) (lf 97867675353126) (lf 7600842263877932630150)) (node (lf 1482805) (lf 9371900836136794882072) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 7896026217641687826484) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 16375513121) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 1134990677302861848) (lf 9076861044835752968266) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 8855274910680699322396) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151126) (lf 9371927886321861476428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067180221) (lf 7231862342004387381256) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270361) (lf 1117010363385823267) (lf 270361) (lf 270361)) (node (lf 499769) (lf 7600896314765679738910) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 141296639623180) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 6125057700878335901710) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3260743) (lf 129752439291926) (lf 9597722763)) (node (lf 61027123585039) (lf 6346391613663047041048) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928551661581) (lf 9297942734051098345516) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314407980) (lf 17247879194) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907429036952849055752) (lf 3309943) (lf 129754318340146) (lf 82209907429036952849055752)) (node (lf 134702322573477) (lf 7822131141761518780444) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157846528083) (lf 7896134305132256542774) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204310192311) (lf 1126007669787672644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822190145161576584) (lf 963857187447529502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261234) (lf 9298086840443081441308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901719) (lf 9372026966613175435342) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099733975230) (lf 801715507845021704) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98967590600869) (lf 8043465042451602014224) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515681) (lf 7896134291938117009438) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 725162012908371982) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 134149948997646) (lf 3162395) (lf 3162395)))) (node (node (node (lf 112710479093899) (lf 3293523) (lf 11140382746) (lf 112710479093899)) (node (lf 3288719377) (lf 9371702677753190219800) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 6863008546213539004462) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 882796797234806822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 115460667523219) (lf 3506557) (lf 135253487173706) (lf 115460667523219)) (node (lf 93694038668630720082395158) (lf 9371702679952213475356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995625029) (lf 8043708259921224646714) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979499) (lf 141303082762348) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 85837127663781805736280084) (lf 900815587817930787) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 6715371534432717832222) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 9298276037806919712880) (lf 14564270233) (lf 14564270233)) (node (lf 3227907) (lf 111060070252556) (lf 3227907) (lf 3227907))) (node (node (lf 1384489) (lf 7895918111459421437968) (lf 1384489) (lf 1384489)) (node (lf 14228717765) (lf 9372080983420424912926) (lf 14228717765) (lf 14228717765)) (node (lf 17114587295) (lf 88520216395790) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 945838390622994452) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9597689991) (lf 3162419) (lf 14093533204) (lf 9597689991)) (node (lf 828759099802173576) (lf 7600959357463881646096) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 118761216090248) (lf 8855274917277769089064) (lf 118761216090248) (lf 118761216090248)) (node (lf 2105553) (lf 137449758998548) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387275) (lf 3228003) (lf 111061680865316) (lf 96216999387275)) (node (lf 1378131176279400482) (lf 8043681219631762702360) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 999913480378728590) (lf 9371873826633658515502) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1675407239156768820) (lf 13557309514) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615582834835) (lf 756688302966595608) (lf 909824988646293554) (lf 100615582834835)) (node (lf 1515577) (lf 6863008536317934354460) (lf 1515577) (lf 1515577)) (node (lf 990910679573217476) (lf 7896161336625625464904) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2072701) (lf 747672307484491784) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 1117004865827602467) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325111) (lf 7822230222052832739358) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253867210) (lf 1157540562082611208) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 1107963581577723918) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 129749754937364) (lf 92918464454791)) (node (lf 130304812884109) (lf 6198808653873847435288) (lf 130304812884109) (lf 130304812884109)) (node (lf 981897982156300426) (lf 7896161319033439420456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8255283307) (lf 1157562553255018518) (lf 8255283307) (lf 8255283307))) (node (node (lf 1187857) (lf 3342703) (lf 129753513033766) (lf 1187857)) (node (lf 64324987412517) (lf 9298239960631389061144) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 8043708256622689763380) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 16510099574) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13745439023113) (lf 819740897712562204) (lf 1126029657402884204) (lf 13745439023113)) (node (lf 12416524441) (lf 7600959364060951412764) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 7896161339924160348238) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445872513900345000124) (lf 97865662087176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 1144046255204073507) (lf 1319065) (lf 1319065)) (node (lf 1056817) (lf 8855274911780210950174) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 17248124940) (lf 14832853197) (lf 14832853197)) (node (lf 3277077) (lf 91268994875406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155085) (lf 3195211) (lf 137449020801046) (lf 1155085)) (node (lf 11142328850567594819598) (lf 7379409281792660979736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724082885) (lf 8043618180232095678508) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 141304022384666) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015049) (lf 3449251) (lf 137450899849266) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 9150296715071022415900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410953392339) (lf 9371900852629469298742) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147509) (lf 111059332350026) (lf 8121147509) (lf 8121147509))) (node (node (lf 50031738724379) (lf 1144001175226703902) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451705688242) (lf 9371900838335818137628) (lf 137451705688242) (lf 137451705688242)) (node (lf 5973385241) (lf 9150548947436481200212) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 6051171644292049518604) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 9371873817837565493278) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 747686058359308302) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 7453286324582622838798) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112711552868493) (lf 3424597) (lf 14093533210) (lf 112711552868493)) (node (lf 7583703085) (lf 7895990173451506008088) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 8043618181331607306286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541573198) (lf 1062940782329954342) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 46732801187861) (lf 3408255) (lf 134154512400466) (lf 46732801187861)) (node (lf 135802102669491) (lf 7895981168451274506268) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 8043735281518988918842) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727731871803) (lf 141303619682414) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120957017759884) (lf 1116988373152940067) (lf 120957017759884) (lf 120957017759884)) (node (lf 12685058205) (lf 8043537107742221467678) (lf 12685058205) (lf 12685058205)) (node (lf 51133398278171) (lf 10805583892) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 134149814779916) (lf 3293443) (lf 3293443))) (node (node (lf 3288670245) (lf 7379454313390888255504) (lf 3288670245) (lf 3288670245)) (node (lf 179226167328840) (lf 7600842277067709333544) (lf 179226167328840) (lf 179226167328840)) (node (lf 761937) (lf 1107974028549603342) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 90162369609748) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 11208351879) (lf 3326259) (lf 16509747220) (lf 11208351879)) (node (lf 59927477723173) (lf 8855337954478412857360) (lf 59927477723173) (lf 59927477723173)) (node (lf 58829174317131) (lf 7822320299542938452008) (lf 58829174317131) (lf 58829174317131)) (node (lf 23757406242) (lf 10066599958) (lf 23757406242) (lf 23757406242))) (node (node (lf 96217938927759) (lf 3178857) (lf 134151425392676) (lf 96217938927759)) (node (lf 100617462112403) (lf 7822347312344609701912) (lf 100617462112403) (lf 100617462112403)) (node (lf 122059683872910) (lf 8855401021365870575662) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104933028021) (lf 14093918290) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 837753097467224088) (lf 945853785665323058) (lf 118209782161559)) (node (lf 3825639449) (lf 8043600157037493141532) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 9150548940839411433544) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658419772) (lf 1107960283042840584) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900802154638) (lf 1144027563506122787) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292335) (lf 7379517371482252951582) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967331868874) (lf 1157559253780561928) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 7231799294908138962958) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 90170020102166) (lf 110511187435657)) (node (lf 1062952877965025420) (lf 7379400274593406222360) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679437) (lf 9298122875837170237480) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 270362) (lf 8255266891) (lf 8255266891))) (node (node (lf 26939175854089) (lf 3178869) (lf 137450094542886) (lf 26939175854089)) (node (lf 64325524299797) (lf 6346391615862070296604) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027432137) (lf 8043618185729653817398) (lf 14027432137) (lf 14027432137)) (node (lf 17114800375) (lf 17249026170) (lf 17114800375) (lf 17114800375))) (node (node (lf 84628054252200188107210760) (lf 1116978477548199964) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487963) (lf 8855337961075482624028) (lf 33539064487963) (lf 33539064487963)) (node (lf 999917878962176150) (lf 9298122896727891165262) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827243729007) (lf 129751499767816) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 417827) (lf 5829855753602429288464) (lf 417827) (lf 417827)) (node (lf 1564849) (lf 7600959365160463040542) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 1157540562351046668) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 7748380186566983991310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 42334217805837) (lf 3342667) (lf 882787997719232534) (lf 42334217805837)) (node (lf 104465417232550) (lf 8043492068447412797464) (lf 104465417232550) (lf 104465417232550)) (node (lf 130305886871749) (lf 8855364991469339918380) (lf 130305886871749) (lf 130305886871749)) (node (lf 138554573168812) (lf 801730904430362660) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 13154238532) (lf 6493974569610265067656)) (node (lf 1098981675520925860) (lf 6715371533333206204444) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119861130461395) (lf 9372026953419035902006) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775554745) (lf 1062964971585765458) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1270064576834273307) (lf 954855485616750627) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9371909845535072895004) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 9372026969911710318676) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 82472767504396) (lf 2105599) (lf 2105599))) (node (node (lf 1324087980348203042) (lf 7822122127965194256400) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1459212463857270853) (lf 9298122870339612098590) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 17248141326) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 882783599672721422) (lf 3522845) (lf 3522845)))) (node (node (node (lf 918828891648401546) (lf 3359067) (lf 16509747226) (lf 918828891648401546)) (node (lf 11879702701) (lf 7379517368183718068248) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 9371783754641110941742) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 1157559255793827878) (lf 7584211053) (lf 7584211053))) (node (node (lf 1243039680132481045) (lf 684626310546522128) (lf 134156257230956) (lf 1243039680132481045)) (node (lf 105015642841239) (lf 6862972507520915324956) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 9298140900131284402234) (lf 64327135043605) (lf 64327135043605)) (node (lf 13946297033705294348346) (lf 141304022384750) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1302559) (lf 954863182198259747) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 9297933719155262193694) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 1157502079175065608) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 945832894944395276) (lf 3416479) (lf 3416479))) (node (node (lf 89462576903014139050622984) (lf 7600833256674315042832) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 9150368779262130241576) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 91270269943828) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 11006148628) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 40133852274697) (lf 3424567) (lf 1107993268392067092) (lf 40133852274697)) (node (lf 11068532865974057410572) (lf 8855364976076177129488) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1486246156383649867) (lf 9371846801737359360040) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8121098281) (lf 882794047717539862) (lf 8121098281) (lf 8121098281))) (node (node (lf 113811198697611) (lf 3342697) (lf 7748515306650433257508) (lf 113811198697611)) (node (lf 102266796671155) (lf 9371873814539030609944) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965263) (lf 9150666020136072118318) (lf 7583965263) (lf 7583965263)) (node (lf 138555110105268) (lf 17248911468) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782145159) (lf 963853888912646168) (lf 1098986069003452484) (lf 118209782145159)) (node (lf 8120639513) (lf 7527109337371195686940) (lf 8120639513) (lf 8120639513)) (node (lf 5839151127) (lf 9372026963314640552008) (lf 5839151127) (lf 5839151127)) (node (lf 139105067245805) (lf 9076473698983914684424) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843072142) (lf 1117009263874179107) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 9297978755151535980574) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 88520081440780) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 9529671694) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900803498022609030) (lf 3342661) (lf 97866601611286) (lf 900803498022609030)) (node (lf 61026184060943) (lf 7895909108658213191704) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 9372026945722454507560) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 111061479538714) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82208726765350394861289480) (lf 3342709) (lf 1098969576329035814) (lf 82208726765350394861289480)) (node (lf 101716973740197) (lf 6862900449926877265948) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 9150485880549023481910) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 909834887673495620) (lf 16712130743) (lf 16712130743))) (node (node (lf 119309428007063) (lf 819741997224189982) (lf 119309428007063) (lf 119309428007063)) (node (lf 11585104751533025091634) (lf 9371864809538799108124) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1108007568553951382) (lf 9298140911126400680014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138711704186097745982) (lf 137448081276936) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1315079681179164706) (lf 7379382255796850196496) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548465) (lf 8855337962174994251806) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 1107974028415385612) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 111060204470286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9887797121271134814221) (lf 3162451) (lf 8707773012386257649686) (lf 9887797121271134814221)) (node (lf 104465350049934) (lf 6715371531134182948888) (lf 104465350049934) (lf 104465350049934)) (node (lf 130305886871693) (lf 9298122878036193493036) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574827) (lf 11140382753) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 115462277578826) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 7822176177757792567324) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 8043681238323460374586) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 1157559258746617938) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025429) (lf 1144006672784883747) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 9371927859933582409756) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 9372026971011221946454) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 90169349013516) (lf 3162371) (lf 3162371))) (node (node (lf 11342766215) (lf 6346391609265000529936) (lf 11342766215) (lf 11342766215)) (node (lf 117111747322053) (lf 9298140884738121613342) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 909815644944941070) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 1107963581578461198) (lf 3490079) (lf 3490079)))) (node (node (node (lf 25840603766799) (lf 3408225) (lf 1126010965704917018) (lf 25840603766799)) (node (lf 11879686313) (lf 8855256894083166552088) (lf 11879686313) (lf 11879686313)) (node (lf 7449731147) (lf 8855337970971087274030) (lf 7449731147) (lf 7449731147)) (node (lf 140753663525040) (lf 11945787425) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 47830836387863) (lf 783705503086960656) (lf 16509747310) (lf 47830836387863)) (node (lf 135801968418967) (lf 8043564128240474112028) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530437) (lf 8043699260418551283784) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067032763) (lf 6051171642093026263048) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870927) (lf 1144014369366392867) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 7600842271570151194654) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 747686057956655112) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3547567) (lf 738668406630416398) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824393) (lf 7822203192758487072784) (lf 97318121824393) (lf 97318121824393)) (node (lf 598025) (lf 7822239234749645635624) (lf 598025) (lf 598025)) (node (lf 1826977) (lf 2105364) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 1107975676205760532) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1204359) (lf 3440943) (lf 11945787412) (lf 1204359)) (node (lf 828759099802173604) (lf 9371765723749927010320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118761216090308) (lf 9371765736944066543656) (lf 118761216090308) (lf 118761216090308)) (node (lf 1777873) (lf 10805428244) (lf 1777873) (lf 1777873))) (node (node (lf 1216014782356914191) (lf 3539297) (lf 7231871364596804927524) (lf 1216014782356914191)) (node (lf 16174686353) (lf 7600959361861928157208) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 8855364992568851546158) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 13154656324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 1134986279256350736) (lf 882803390882021426) (lf 1252047979033067543)) (node (lf 9076653869361651925158) (lf 8043591149838238384156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771141) (lf 8855365006862502707272) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144052860663316666) (lf 9076437670186895654920) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 86440483642843358226989070) (lf 1117002666804314147) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 909815644542287880) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260681) (lf 909805195020632078) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188989886728896521) (lf 3408193) (lf 115456103563284) (lf 1188989886728896521)) (node (lf 103915460010125) (lf 9372026932528314974224) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221707) (lf 9150512894450206359592) (lf 120410282221707) (lf 120410282221707)) (node (lf 197919609782312) (lf 141297311399958) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 7600842271574581174410) (lf 3244399) (lf 107763280150566) (lf 7600842271574581174410)) (node (lf 31339638579237) (lf 8855401009271242670104) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 9371765743541136310324) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 16375881844) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7896026205551489900678) (lf 1143997876691820568) (lf 9224434997425697816650) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 9372026965513663807564) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664527037) (lf 91268592222216) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270353) (lf 1144031961552699427) (lf 270353) (lf 270353)) (node (lf 499761) (lf 7822257243650597011486) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 9395511308) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 90169483231246) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3293511) (lf 10067230742) (lf 13624254603)) (node (lf 11142112670088899641358) (lf 6420178589958019465240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114947140) (lf 9371729710346070769708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749316948012) (lf 141303619682330) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 79724190736521) (lf 3375481) (lf 11946278962) (lf 79724190736521)) (node (lf 134702591025317) (lf 7895918118056491204636) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823237144659) (lf 9298086854736732602422) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577650871) (lf 945866983227408458) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878685320454280) (lf 1080950779503992862) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1126004373065261234) (lf 7896161312436369653788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401625) (lf 9372081009808703979598) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118423230) (lf 882780301137838088) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11544101029) (lf 9297843639466133225488) (lf 11544101029) (lf 11544101029)) (node (lf 2105529) (lf 8043708244528061857822) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 88520215707662) (lf 6376054863) (lf 6376054863)) (node (lf 3244315) (lf 135249460641806) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112711552835723) (lf 3342675) (lf 11945787418) (lf 112711552835723)) (node (lf 7583703087) (lf 7895981166252251250712) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 7600878309163263246382) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 909818394999078950) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004497941) (lf 3539325) (lf 137452510462026) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 6862963500321660567580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 8855364999165921312826) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827377979483) (lf 1108015261510713452) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280076) (lf 927837185984806947) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 6862945487022662680606) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 9372063014101892137072) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 115458116829196) (lf 3252619) (lf 3252619))) (node (node (lf 22542605918217) (lf 8043492064049366286352) (lf 22542605918217) (lf 22542605918217)) (node (lf 14228750533) (lf 6715398561528040243240) (lf 14228750533) (lf 14228750533)) (node (lf 778333) (lf 141296774529038) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 82470754238484) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 10134560903) (lf 3195187) (lf 15838576660) (lf 10134560903)) (node (lf 828759099802157192) (lf 7822320286348798918672) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 972891882211803272) (lf 9150422822457658785832) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1712289) (lf 141297310711830) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365063) (lf 3260771) (lf 115459727441956) (lf 87420906365063)) (node (lf 1378133375302656034) (lf 8855337958876459368472) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114363102478478) (lf 7896161322331974303790) (lf 114363102478478) (lf 114363102478478)) (node (lf 1675405039931916340) (lf 17248632906) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118207768879251) (lf 783709901133471768) (lf 9002920932959310135346) (lf 118207768879251)) (node (lf 3825655849) (lf 7379517370382741323804) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854716114) (lf 8855392028460266979400) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732084845) (lf 9126969352) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 1135019264605519907) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 7896017198347805163550) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051474) (lf 1157554855733985288) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3195149) (lf 1125977980355641358) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110510650499207) (lf 3522881) (lf 135247849963540) (lf 110510650499207)) (node (lf 846773498580074636) (lf 6420169582758764707864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113263389532298) (lf 9371900844932887904296) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742795) (lf 90170758299674) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 3457393) (lf 11140972582) (lf 9346855575561)) (node (lf 64324987412501) (lf 9372026936926361485336) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 9150512901047276126260) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923154006) (lf 17248993398) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 31337759301653) (lf 954848888546943004) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622825) (lf 7822320292945868685340) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 8855392031758801862734) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 107761266884616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319057) (lf 1135043453861691427) (lf 1319057) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 9150422816960100646942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 882794047046451212) (lf 16980353243) (lf 16980353243)) (node (lf 3293461) (lf 6567788565847425204238) (lf 3293461) (lf 3293461)))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 7453286328980669349910) (lf 24740957921293)) (node (lf 97318524477583) (lf 7600770210677578252312) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 7527172396562072010796) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 11006148641) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059465) (lf 3506553) (lf 111063828348996) (lf 114908697059465)) (node (lf 1098981675520925874) (lf 9297870667660967264284) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 118211795902611) (lf 8855401025763917086774) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121131065) (lf 141300801060938) (lf 8121131065) (lf 8121131065))) (node (node (lf 50031738740763) (lf 783718697226534947) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 8043744272225569259548) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 9298122900026426048596) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 78074720927756) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 6862891436130552741904) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 7896161313535881281566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 1157516373229092878) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 801718806379905038) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552966797) (lf 3490133) (lf 15838576666) (lf 112711552966797)) (node (lf 3288670225) (lf 8855220865286147522584) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 8855274920576303972398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666798638) (lf 91270270533670) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1243022086335823893) (lf 3441023) (lf 135254024044626) (lf 1243022086335823893)) (node (lf 101717107859607) (lf 8043555121041219354652) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 8043744288718243676218) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243630651) (lf 135250735710318) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120958896832669) (lf 1144009971319816227) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091061) (lf 9297915704756752678942) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 1319041) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 135249326424076) (lf 3318163) (lf 3318163))) (node (node (lf 2751766537) (lf 7895963147455695224848) (lf 2751766537) (lf 2751766537)) (node (lf 21878128712) (lf 7822203205952626606120) (lf 21878128712) (lf 21878128712)) (node (lf 729169) (lf 1157562552718147598) (lf 729169) (lf 729169)) (node (lf 3211559) (lf 213012) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 11208417415) (lf 3391797) (lf 16778215444) (lf 11208417415)) (node (lf 59926403915789) (lf 9298059812248247402512) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979623499) (lf 7896107275837910876200) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023591) (lf 10805755926) (lf 2023591) (lf 2023591))) (node (node (lf 113810124972175) (lf 3211625) (lf 135250937036836) (lf 113810124972175)) (node (lf 102816485367955) (lf 7896134288639582126104) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 9150548926545760272430) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 17248698450) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985488019) (lf 900803493189935128) (lf 1062947375977168946) (lf 100615985488019)) (node (lf 8120639541) (lf 9297978754052024352796) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 9298122893429356281928) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 82472499068936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999887088878010510) (lf 963886874261880867) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819292319) (lf 7600878300367170224158) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 1107974028146950152) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 7453160223793056235534) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 7231862349700968775702) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 7526974227183351070744) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921925) (lf 9371909852132142661672) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355992209000642732106) (lf 1318938) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 44531361898505) (lf 3195253) (lf 7748515307749944885286) (lf 44531361898505)) (node (lf 64324987297813) (lf 6420178592157042720796) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 9297996782744185028662) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672215) (lf 1098976176418750514) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107194376) (lf 1134992876326117404) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576115739) (lf 9298059818845317169180) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571222) (lf 9371909873022863589454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243663423) (lf 9127706632) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 1564833) (lf 7822320294045380313118) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1062938032141598732) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 747675610851360782) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1207006483456327693) (lf 3391821) (lf 9002893895968383074326) (lf 1207006483456327693)) (node (lf 96768768655502) (lf 8855148807692109463576) (lf 96768768655502) (lf 96768768655502)) (node (lf 112713566560397) (lf 9371873825534146887724) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957301805228) (lf 1107975679092113444) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7674566190327676371080) (lf 3244411) (lf 134153572876356) (lf 7674566190327676371080)) (node (lf 1499191) (lf 6862945485923151052828) (lf 1499191) (lf 1499191)) (node (lf 117661972979858) (lf 9372062982216054931510) (lf 117661972979858) (lf 117661972979858)) (node (lf 136905641107641) (lf 1157554860700041298) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1270064576834289691) (lf 963862685005709347) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074925) (lf 8855419025868775440412) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 9372081013107238862932) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 7231799293808627335180) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 8043483056850111528976) (lf 100617059377319) (lf 100617059377319)) (node (lf 178125984563269) (lf 9371909846634584522782) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587355) (lf 801729253887852558) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 9076680867865308987406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 918828892453707914) (lf 3539291) (lf 16778215450) (lf 918828892453707914)) (node (lf 11879702697) (lf 7600878297068635340824) (lf 11879702697) (lf 11879702697)) (node (lf 5436465227) (lf 7600959373956556062766) (lf 5436465227) (lf 5436465227)) (node (lf 7584210993) (lf 1107976778603741222) (lf 7584210993) (lf 7584210993))) (node (node (lf 1243039680132513813) (lf 711647908310794256) (lf 135255768875116) (lf 1243039680132513813)) (node (lf 135802505322675) (lf 7600842270470639566876) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 9371927876426256826426) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13946306040904549089338) (lf 1108019659557224564) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 17044242358287) (lf 963870381587218467) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 67626072694811) (lf 725157614459142152) (lf 67626072694811) (lf 67626072694811)) (node (lf 3449251) (lf 1107962482066833420) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824421) (lf 9371720687753653223440) (lf 97318121824421) (lf 97318121824421)) (node (lf 598085) (lf 9297942731852075089960) (lf 598085) (lf 598085)) (node (lf 1827033) (lf 141298384551956) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 882795691481792532) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 40134926016521) (lf 3522871) (lf 1062960569982205972) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 8855391997673941401616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1486246157188956235) (lf 9371864816135868874792) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7583899689) (lf 909815645481811990) (lf 7583899689) (lf 7583899689))) (node (node (lf 113811198828687) (lf 3457387) (lf 882795694300626980) (lf 113811198828687)) (node (lf 100067639189650) (lf 7896161310237346398232) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436465169) (lf 9298239972726016966702) (lf 5436465169) (lf 5436465169)) (node (lf 136355885252788) (lf 901153) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 6715326495144419672198) (lf 981868287690563608) (lf 1126007667170328644) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 7822257242551085383708) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 9372062992111659581512) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245789) (lf 9127018504) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 1144030862041055267) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9371765731446508404766) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 141296639574028) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 909805195020681230) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294115631238) (lf 3162439) (lf 107762206408726) (lf 900812294115631238)) (node (lf 34637770711055) (lf 8043483061248158040088) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 9372062974519473537064) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 141300800765978) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907356971112272592904) (lf 3211639) (lf 107764085456946) (lf 82209907356971112272592904)) (node (lf 134702591025331) (lf 7379409283991684235292) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 9371846809433940754486) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 945863684692525124) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 828750302635278472) (lf 900806791724818462) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393267) (lf 7896134290838605381660) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 9371927887421373104206) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 7231925392399170682888) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1315079681447600162) (lf 7600743184681767469072) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548449) (lf 8043699237328807100446) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1125988426924900364) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 115458251046926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95117487743115) (lf 3195219) (lf 9002956946363166375958) (lf 95117487743115)) (node (lf 1450033) (lf 7379454317788934766616) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 9371927868729675431980) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929871) (lf 11141390374) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 3416479) (lf 129755928952906) (lf 12013723795)) (node (lf 65424633258023) (lf 7895963154052764991516) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369477) (lf 8855337977568157040698) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315055288) (lf 1108000967859552338) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129237069845) (lf 918828887084204067) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 9298239962830412316700) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 9372062999808240975958) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 91268860657676) (lf 3187075) (lf 3187075))) (node (node (lf 12282355879) (lf 6862900443329807499280) (lf 12282355879) (lf 12282355879)) (node (lf 116561924391109) (lf 9371927861033094037534) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 945844441963970574) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 738672804676943892) (lf 3522847) (lf 3522847)))) (node (node (node (lf 43432789811215) (lf 3440993) (lf 115456103563290) (lf 43432789811215)) (node (lf 11879686289) (lf 9297978751853001097240) (lf 11879686289) (lf 11879686289)) (node (lf 5302214671) (lf 9150485876150976970798) (lf 5302214671) (lf 5302214671)) (node (lf 140753663295664) (lf 11946696754) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 47832447000599) (lf 900799095143424016) (lf 16778215534) (lf 47832447000599)) (node (lf 105015642742935) (lf 9297942725255005323292) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771155) (lf 8855355999663247949896) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578660539) (lf 6124958618387998687240) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 1116994970222805027) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 7822203200455068467230) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 9127075848) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 747675606019375118) (lf 3383707) (lf 3383707))) (node (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973286981) (lf 7896026211044618059816) (lf 5973286981) (lf 5973286981)) (node (lf 1810649) (lf 97867339808788) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 11140382740) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1204363) (lf 3506479) (lf 13153894420) (lf 1204363)) (node (lf 792726454291169416) (lf 8043618164838932889616) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362699776136) (lf 7379535391378320605224) (lf 114362699776136) (lf 114362699776136)) (node (lf 2105561) (lf 141303619682324) (lf 2105561) (lf 2105561))) (node (node (lf 1216014783430656015) (lf 3162467) (lf 97867541135396) (lf 1216014783430656015)) (node (lf 1466419) (lf 7822320290746845429784) (lf 1466419) (lf 1466419)) (node (lf 122609439694991) (lf 9150512897748741242926) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 17248583748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047979033116695) (lf 702645107102547992) (lf 7748542335944778924082) (lf 1252047979033116695)) (node (lf 9076653869361651925142) (lf 9150395794262824747036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 9150512912042392404040) (lf 134705007206597) (lf 134705007206597)) (node (lf 138555311210682) (lf 675614712372822024) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 86441664234464075638292494) (lf 1144024264971190307) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341871) (lf 6715425577628246376478) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 945844441561317384) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293449) (lf 78072707710990) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989886728962057) (lf 3440961) (lf 1108000964973576212) (lf 1188989886728962057)) (node (lf 130304812884133) (lf 9372080975723843518480) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410416439435) (lf 9298086847040151207976) (lf 120410416439435) (lf 120410416439435)) (node (lf 197920146653224) (lf 1157559254720086038) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 7600842271574581174406) (lf 3285391) (lf 111061815083046) (lf 7600842271574581174406)) (node (lf 33538661834789) (lf 9298122867041077215256) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 8043618184630142189620) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 17248977012) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7896026205551422750854) (lf 711654505380560924) (lf 1098989367538335818) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 9372062994310682837068) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445872513900345131228) (lf 7231871349203642138632) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319071) (lf 1117024657037197347) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 7896044219945569435678) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 10805673996) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 7231862345302922264590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13624270987) (lf 3342663) (lf 134150485868566) (lf 13624270987)) (node (lf 11142328850567662002190) (lf 6641539518842936737816) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100344827939109294114947084) (lf 9297978762848117375020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845393964) (lf 135250735710234) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 97316511015053) (lf 3408249) (lf 134152364916786) (lf 97316511015053)) (node (lf 134702859460773) (lf 8043492070646436053020) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505580115) (lf 9371873831031705026614) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050661371592886) (lf 111058056986657) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673631771) (lf 1116979577059827742) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705696443) (lf 8043735265026314502172) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385289) (lf 8043744303011894837332) (lf 5973385289) (lf 5973385289)) (node (lf 1153061708849987774) (lf 945830695921139720) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12080971941) (lf 5829873768000938803216) (lf 12080971941) (lf 12080971941)) (node (lf 1450145) (lf 8855364983772758523934) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 141296773840910) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 137448483930126) (lf 3277083) (lf 3277083)))) (node (node (node (lf 95118293082253) (lf 3375445) (lf 13153894426) (lf 95118293082253)) (node (lf 3288703017) (lf 7600842268271616311320) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 7822239238048180518958) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 945847192018108454) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 3359103) (lf 129756465823826) (lf 46731190542357)) (node (lf 101717107957927) (lf 7527046286976412385308) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 9298086856935755857978) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979451) (lf 1126029660020228204) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736230924) (lf 963865983540641827) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 7822176178857304195102) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 9372081028500401651824) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3260675) (lf 129751768203276) (lf 3260675) (lf 3260675))) (node (node (lf 2751782949) (lf 6346436645261274316816) (lf 2751782949) (lf 2751782949)) (node (lf 5839118409) (lf 7379481348182792060968) (lf 5839118409) (lf 5839118409)) (node (lf 778329) (lf 1098966829294845966) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 1098960780235292692) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 11208302727) (lf 3277107) (lf 901140) (lf 11208302727)) (node (lf 1417261) (lf 7896107262643771342864) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7527172394363048755240) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 738678859641421846) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387271) (lf 3309923) (lf 129753378816036) (lf 96216999387271)) (node (lf 1378133375436873762) (lf 9298059816646293913624) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 999913480378728590) (lf 9298113871936450363438) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1675407238955171892) (lf 14093533217) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985504407) (lf 810731499300347928) (lf 9076707909254282559538) (lf 100615985504407)) (node (lf 3825655833) (lf 7822239228152575868956) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070630109380) (lf 9298113886230101524552) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727329366077) (lf 945830694041583624) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014031999119) (lf 1080977167783411747) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325087) (lf 8043591150937750011934) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051466) (lf 88519813742600) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244301) (lf 6124994650483552600078) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261111943) (lf 3547567) (lf 10066542614) (lf 110512261111943)) (node (lf 1062952877965025444) (lf 6715317487938654404632) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119860459298954) (lf 8855401018067335692328) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255299691) (lf 91270269943834) (lf 8255299691) (lf 8255299691))) (node (node (lf 26939175854093) (lf 3482023) (lf 134151559610406) (lf 26939175854093)) (node (lf 31339638464533) (lf 9372080980121890029592) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948559) (lf 8855392017465150701620) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 16778215457) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 31337759285257) (lf 963856087935901724) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 7896107269240841109532) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 8855401038958056620110) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872510601273245884) (lf 111059801817096) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 303139) (lf 1144050653250650147) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 9297996769550045495326) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1157532865769537548) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 7231871352502177021966) (lf 3326229) (lf 3326229)))) (node (node (node (lf 42333143965709) (lf 3260747) (lf 7748515298953851863062) (lf 42333143965709)) (node (lf 105015105872015) (lf 7822131139562495524888) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 7600977387255553949740) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 11007172644) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316510998665) (lf 3539321) (lf 115461874925636) (lf 97316510998665)) (node (lf 1098979476296319140) (lf 9371657643955939688476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410819158163) (lf 9150548930943806783542) (lf 120410819158163) (lf 120410819158163)) (node (lf 113643749955258445950812216) (lf 1098989370558283850) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1270046982769180699) (lf 900812289282998307) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 8855401011470265925660) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 9371909876321398472788) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 9076437672385918910476) (lf 1056889) (lf 1056889))) (node (node (lf 1324083581899038754) (lf 7379400270195359711248) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1613893) (lf 8043735266125826129950) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 9529729038) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 9002812826777043746830) (lf 3473693) (lf 3473693)))) (node (node (node (lf 774704907479523466) (lf 3539285) (lf 901146) (lf 774704907479523466)) (node (lf 7583703081) (lf 6715425574329711493144) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 9150422825756193669166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538449985582) (lf 141298385141798) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1243039678521868309) (lf 3506559) (lf 137453047332946) (lf 1243039678521868309)) (node (lf 135802102669463) (lf 9297933718055750565916) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 8855419042361449857082) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827243499579) (lf 141303753916526) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224588) (lf 963869282075574307) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12684992669) (lf 6862963501421172195358) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 141303082745889) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 137448349712396) (lf 3326211) (lf 3326211))) (node (node (lf 3288670217) (lf 8043537100045640073232) (lf 3288670217) (lf 3288670217)) (node (lf 21878194248) (lf 7895990182247599030312) (lf 21878194248) (lf 21878194248)) (node (lf 1056857) (lf 10804740116) (lf 1056857) (lf 1056857)) (node (lf 3227943) (lf 97859890528276) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1122313) (lf 3424565) (lf 945853783786012692) (lf 1122313)) (node (lf 59927477723149) (lf 9371864802941729341456) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519692063703115) (lf 8043681228427855724584) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2015398) (lf 17248206870) (lf 2015398) (lf 2015398))) (node (node (lf 113811198713999) (lf 3228009) (lf 137449960325156) (lf 113811198713999)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 9298122879135705120814) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 15838576673) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 927825091356811288) (lf 1107983372787761202) (lf 118208171532435)) (node (lf 3825541145) (lf 9371765730346996776988) (lf 3825541145) (lf 3825541145)) (node (lf 6376054867) (lf 9371909869724328706120) (lf 6376054867) (lf 6376054867)) (node (lf 114852675792889672121417788) (lf 7231799291609604079624) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581619609750) (lf 981901273039798307) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325175) (lf 7822239229252087496734) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 725157614727577612) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 7748308128972945932302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261243017) (lf 3260741) (lf 9076536757075279380502) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 7600761203478323494936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458688581) (lf 9150666016837537234984) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 2105370) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 3277173) (lf 9002893904764476096550) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 6641539521041959993372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 7896107283534492270646) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 1157560356110778418) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 101715094462601) (lf 783713199668355102) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624193450011) (lf 9371846795140289593372) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108004270019068054) (lf 8855419053356566134862) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457138711704186634747966) (lf 134149546344456) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 29140078370853) (lf 6420151563962208682000) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105535) (lf 7896107270340352737310) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 1157554856002420748) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 97866064740366) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1207006484530069517) (lf 3457357) (lf 9076680872263355498518) (lf 1207006484530069517)) (node (lf 104465417232526) (lf 9297870665461944008728) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306960629963) (lf 7896161321232462676012) (lf 130306960629963) (lf 130306960629963)) (node (lf 138554371571884) (lf 1125990077601628196) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674638256168252850316) (lf 3277179) (lf 135253084520516) (lf 7674638256168252850316)) (node (lf 65424767508531) (lf 7379454319987958022172) (lf 65424767508531) (lf 65424767508531)) (node (lf 119860996235410) (lf 9372080996614564446262) (lf 119860996235410) (lf 119860996235410)) (node (lf 1153058410315284696) (lf 115459526344786) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 1080956277062172707) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 9150566931048665137180) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 9150666042126304673878) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 675616917301673996) (lf 2105593) (lf 2105593))) (node (node (lf 11745435815) (lf 9371648630159615164432) (lf 11745435815) (lf 11745435815)) (node (lf 178126521434181) (lf 8855419026968287068190) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070879) (lf 801718807654973454) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 9224434964440348983310) (lf 3408159) (lf 3408159)))) (node (node (node (lf 918828892453732493) (lf 3318163) (lf 882803388063301658) (lf 918828892453732493)) (node (lf 11879702673) (lf 7822239225953552613400) (lf 11879702673) (lf 11879702673)) (node (lf 5436465167) (lf 7822320302841473335342) (lf 5436465167) (lf 5436465167)) (node (lf 111225898279995991998988336) (lf 1157560355305472038) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 756683904920084496) (lf 137454792163436) (lf 1237015)) (node (lf 100617327796375) (lf 7822203199355556839452) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 9150666026733141884986) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140443) (lf 1157562559697469558) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34636696870935) (lf 1080963973643681827) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 6862972508620426952734) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 141296371138568) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 1125976880844750860) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 7379481334988652527632) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899512329) (lf 9371729708147047514152) (lf 4899512329) (lf 4899512329)) (node (lf 1827025) (lf 270356) (lf 1827025) (lf 1827025)) (node (lf 3375401) (lf 945846087204503572) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 40134926082057) (lf 3391803) (lf 111058056986644) (lf 40134926082057)) (node (lf 97318390243469) (lf 9371900831738748370960) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486246157188972619) (lf 7822347321140702724136) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8120770601) (lf 1157540563022135318) (lf 8120770601) (lf 8120770601))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 9002893903664964468772) (lf 6420178585566483398790)) (node (lf 102266662445202) (lf 8855392002071987912728) (lf 102266662445202) (lf 102266662445202)) (node (lf 5436448841) (lf 9372026949020989390894) (lf 5436448841) (lf 5436448841)) (node (lf 138554908508340) (lf 1319022) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 7895918115861830975622) (lf 1080947480969109528) (lf 945866979804856394) (lf 7895918115861830975622)) (node (lf 12416639145) (lf 7896044218846057807900) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 8855365009061525962828) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067245757) (lf 882780298318921736) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270367) (lf 981902372551442467) (lf 270367) (lf 270367)) (node (lf 516153) (lf 7379535385880762466334) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 725162012774154252) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 78072707760142) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652502150) (lf 3211591) (lf 111060741341206) (lf 900812294652502150)) (node (lf 61027123585063) (lf 9371648634557661675544) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 9372080988917983051816) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 129753177489434) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 111062620389426) (lf 82209907429036952849072140)) (node (lf 103915996995749) (lf 7526983236581629083676) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 9371864823832450269238) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 1157559257807093828) (lf 17114783959) (lf 17114783959))) (node (node (lf 972865490711134344) (lf 927828389891694622) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001528610995) (lf 8043708243428550230044) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 9150666037728258162766) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889951) (lf 7748434226463977652232) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 99517413531813) (lf 7822104113566684741648) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 9371864810638310735902) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 88520215658510) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 129751902421006) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112709673787531) (lf 3227987) (lf 11006148634) (lf 112709673787531)) (node (lf 3288719405) (lf 7895963151853741735960) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 9372026947921477763116) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929839) (lf 11141128230) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 3441021) (lf 13556891722) (lf 14161207443)) (node (lf 65424633258007) (lf 8043537106642709839900) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 8043699252721969889338) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410180837560) (lf 1157560358258262098) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 33537051025421) (lf 1080958476085461027) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 9372026939125384740892) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 9372081014206750490710) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 97865930522636) (lf 3195139) (lf 3195139))) (node (node (lf 12282290311) (lf 7379409277394614468624) (lf 12282290311) (lf 12282290311)) (node (lf 116561924391109) (lf 9298239963929923944478) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587343) (lf 1062938032275816462) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 10066509844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 43433863553039) (lf 3473761) (lf 135247849963546) (lf 43433863553039)) (node (lf 16174686381) (lf 9371765728147973521432) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556239) (lf 9371846805035894243374) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011597390000) (lf 11946434610) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 47832447049751) (lf 927820693310300176) (lf 135256305746036) (lf 47832447049751)) (node (lf 135802505322647) (lf 9371729701549977747484) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 9298077857433082495048) (lf 121510330785989) (lf 121510330785989)) (node (lf 139654890217690) (lf 78074452492296) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 52231030431771) (lf 927851479636181027) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 7895990176750040891422) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 10805641224) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178761) (lf 9529622542) (lf 3178761) (lf 3178761))) (node (node (lf 97318121808009) (lf 7379517363785671557136) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899512329) (lf 8855256902879259574312) (lf 4899512329) (lf 4899512329)) (node (lf 1810641) (lf 107762944606228) (lf 1810641) (lf 1810641)) (node (lf 3506477) (lf 882796790993436692) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p38866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493646e88daa48f1f9c41cc877107149162b4851509b101963a9875719aa1d6466987550c16181c30c8cbd00ca194434c8edb87b61012032c0650ea61d5c66a875519ae1d64669861b180a0f1432982cb248a3292032cedb0ea61d64669875719aa186465e861b180a038414e87590eaa0f241e286530ca206fc106802f0012019472c4edb8ea61d64669875719aa186465e8755248e194c3288edb07b648f63aa875319ae1d5c91e8cd49db71d4c3ac8cd30eae335430d8c05078a0efc76d924b837e0b4a3e0c77b0f813b6e3a9875719aa1d5466b8ca50d0a3b6c30386010a123afc66584eb1c0d491e3a9875919a61d5c66a8619197a182c3039247080949260df8204a48f1d643aa86510ea6334c3ab8cd50c3232f41ed8698a48b1a1475352438dd6392a920c3d51063184c418923f91a2221a91ecccb0d063a9a91dc60707960f140a0800d028948e630083cb077e05c291bc3bf076e1d941a252358eb21d54328486189921d9e0008861114e1d9a919c7eb0eff23443bf51b98fea46e41f75231856a06f2917c7530bbe183a916c38f03312bbe9168353069e2bba916cae506ba2c9a903d207104d48ae25991e4a4530edc2fc8198a44f17c439c88e710f148961b59223835205b2910c4d50b15487e03f807d148948761398232a437156c2864bb3895a174c90a8bb30c1e10846d7c55b07c919fe3ac84b90cfd36b66d68daf079948661ed85b108d9485e3ac867ea42b16a42d583e4a427293403d8a66a42320941d6520f8ce619b2906c0ff14e92ece256848a96f32ecc03f807d16f12ece5d9807b18e947ee8fd83aca41706fc10652098ef62212903c775119148162f887cb11ba21ea5f2cc05070e2f92901c8dd0ff548060d485b900da05ba8ffc8dd10d122063bc88810be147f61ae88598b4618fc10e84490ffe220c42c47fd8ffa22bc47051fb9046239e47488e6a3f310842c547b391a61eca8fbc5610db947d60aa91f390be1f1645f87c4a3e312fc07151ef867e0bc414d51ed867e0bc41504e5984f60da40df822c9caf395c72c83cca3d706ac0a18607079947a60b382b90f9a205e4658816859706fc1b482caa3cf0da413d83cc827b06ac09e4193834e064a8f2c3db081937d66f98df50799478e2db872ea3c33a0473e83cca3bf397473083cca3bb0e2c1a051db8c5a40328eccdf91bf60f320a1c1ab0285475e1c68346a3ab069c1c78192a3a7213442f47ef8fde474645f87968e7b1d2c39e51cf8e9a169c1d68167104a212646e87ca8ebb1d7442451cd90be218e45f88d48edb218c347876d1171227e468889e8ebb1d7444f8646a3971d7444f8640a3931fb40e748899112184a3dac8a70f69471e3ac87550ea635143318d40a38b09046e94c0d8c0217e4070858c9817182c1e583c900d6035a603c7590eae30346038619181546d68da83eca38721dc42247718fea13243b88864a38345c43f551bf8ec61f128d8c7590eae46c28dec7710fe946ee3fa83f123731dc442347618ec220fc1f8479591a61e528d3c47d234d46de0d89144a36b211443b87f2901f0cc43804769901e1da48d9c767000133463ac87570c3a187c66851b18c3a187c6ab51af8a3246b61f891ab899246a641f88d310b9469e3169164909b22fc42647658eaa1d4c3b286fea34b0f648bbc8310eba1d6e3ad8000911b06c48bb47e98ee21fa23b2c765111a3a528d1c7590eaa4622899c45507c922363aa91870c0217e43b2858b0ad21d643ab860707960f241df888d0d321a6c8b384db054605b42859133045a194c0d88e51098e36ac74d885b042a1d743ef81bca2671d643aa83c9077e011422a8651045e01d2446cea11d4e15a40d891a32266184c446876910c2131c2768dfaa3471d643aa86510866114c74384e92343131c8cfc3d9233b456c42d519b878a0efc16651538002454c0de519982b2054c07a87c30f4b23443d2519782b2054a8bfc1b122fd46560068008a3271a14341828d23234604263518f90ee218a8c6c613098e22348c5c8a710c11fb630987ed11a622228c4c4530ca1461e3aa8753077e0edc8c2c3410e01460e264828f2303218c43b8810a2ff09040e947658b121d928bec1e703a145263099149051d45ee0ac80f485170a2c40687610fda07428bcc5030d3145de16e828ea2eb22343095173901645c646887dea2df45b48a48612a2db0aac146478b91a21e2a89cd139109945ae1568613051a45264469143914e203a3b1c8bf0ec51d963b28ea091170314005804301451d962b487590eaa450c32887650c623a323b2c4330ad245ac3b2888b229145ae426841d1d1945a623d841ea2cf1d5c3aa82c30d3545968af841ea28744cc0d88e8d0c2611ec4478851083d31063ac875522863102428c87710a130de3ac87570ea630f461b866317e5458e20e884d0eca45863b18000a2bf44f4426515da27e212a8adc8d11061450e3ac87550c7a18fc64e4c43a2861fb2620cc430c7231028acc613111e1dae3b6876b0001455e06e9155802200228a9c7df11a21d6a8a8c15900b1453e021914d801600228a5c043001145260d88612a28f0fc48a2c83f22871d843afc75f00014506444913f91a620fa89ec7652277222c3095139917e222a89bc8d30fd944d60d88e60a26718a474d51318362074a897c1b3051544b630586070809) (ReplayFast.packedGroup 6 0x1fec10c5253834604d4061924f8f7a232c3ce51938c16181c1e483c50416102c5df4edf8eb21d4c30385f9078a0edc29c83091ab603f4032486d8ef221b23ead23b24721f5407b87590ea626ac3aa8d670eae35943a4810924ba043408580dd01be2f845af8d5b00ca1b1c2a186a906220e047248edf1d6e05240a3919319f21b3c91b88cf05ca20763bd881c8fab48e407b804b0eb21d4c30085f907960f241e283bf076e0024021804524ba48a45af8be11b8e48f403281131ab617243ea8149028e358467c858f06821d9417b91de8fab1d543a987591ace0d7c2d381a10e920efc1db81650f921f443be87790faa238c0c4871506f61b841a38cf8a47b1d543a987591ace0d7c2d381a10e9218042fc8381247a05943e487d10efa1de43ea88e303121c542e186e10b1e358291ec3810ea61d5c3ac8d6506221d546b3835f0b4e1d2430085f9077e0edc0a481471ac233e42c783410dc21d94143871505c6236471ec8e9103138c63aa87530eb2359c1af85a7079648a45f080f70eae35943a486010bf20efc1db8e451bd205240a3817b1ac233e42c783410dc21d9414387151ce6236417b877d00ca206418882e29b8f1d4c3ac83cb24522f843aa8d670eae359430386010bf20f141df86810d061a146a98cb10a1a0b346e3812709b20bdc148858f19f21d940a38e309b8f1d4c3ac83cb24522f8430585f90996358424581491a86371c23e8e3ca4730f2c1e28607028148160d081490b8648140b252358eb21d4c305860107960f241df846d084a011c2118d6101ae05bc9148d43144a2d7c5f0807d0292371a3dfc8830f7d32f60238cbc98ff31fc64583e7193147a61c083aca2830d7c0b344a18eb21d4c25084971a853356342924e99530fec66a4c618eb21d4c6308619195131863ac875318c2346a6c6cd6f10f1360e2f8879f8f7a232c43e47778eee1e7a43ac77b10e935be47487d49a5304d492881669a4f1ac4692c80d117b234c45e4d018672452260ec1f9038d0a2e0d8828a96771d643aa8753167630746b34ce181b62892654c61f1875318630d8c1a98a31aa46ad4c1d8c7a318259dc7590ea62cea5dfc7590eae1d4c6b28c3b0c3e346a59dc6390c7e317a50bc0f90f471aa4714426b8ef61e8a0c0c18104d648d46c6426b830248d43a987571a4e1d5469487591a4a0f241e28c510c32186c6808c1d041a005c01a8a171b062cec91c87590ea6349450b84a9246a1d546948c510c7635bc1ae826b03021d24025807324a6030c022879b19c21dcc46d871287d30fa4548d1410c2506063ab87531a4e1d6469281810c3630720c0c7530eae349c3ac8d25030218646804181a4b2012c0da87530eaa34a43ac8d25177e005c01a8a17034a09c425480c30f361dcc3fd8181195206fc628863b06ba08720c0c753177e00dc5488035142e1d5c69387551a521a140c04bbfa4b21d4c3ab8d270eaa34a430083cb077e2efc3428ca9037e05b430583cb079201dc03a804301b12efe92c804b036a1d5c3a98d270eaa34a4305860707960f241e28bbf142e0364021925d167601d42d3835f037e32a418a91e901ca48f28f4c1a123d149761e58601077e05b25dfd2590c020f2c1df80ab177e06fc0b68076977f1d4c30383cb078a32a491e81818ea618041e583bf030203940b68b3a83031d5c3a98d270aa20c543aa8d2906b21d6469284a904e2069492c804b036a1d242fc83cb076e0ae440a87730f361eec41280bf02620eb403c80f70302066c5df5259a46a0f241df82330ea61d5c69387591a4a1864680861b183a496c50b92350eaa34a430083cb077e314431d8db7009a496292dc60b07960f2401a80daa4b305c459d4887910e184a89cc6132272106a929c7570ea6349c3aa8d29078a0efc340868505a632a2928c7cb11ba1eea456c777115948f60a28a909b730f141df8d238d020b4a670c6e10ea61d5469486010bf20efc1db83470b1e33843758d229b1b0f241df822e9b07055c107863b009a01dc6db4cd78eae1d5434d4b0981d2039c5844cd587ea360a65fc02b001132f60098008994b0f241e2914d041501963ac87570ea6334c66a80650c3232f2624c1bf045d301630383cb078a050491d8a0581ba0022032c60b00ca005c0c1c607081501b61ed851280cb01943a9875719aa1d64669875519ae182c30383c9078a186c602806d1b1a1034106863b0c72312465f81bf07b6329435086851b2501b63a9875919a61d5c66a861b180a1d5466b9251006e00d453f8a05034612a40368cbf0b4618e40c1804b01861e6c3b9885508920f3c89641838ea61d64669875519ae18e40328db7009e48f2036c7530eb2334c3ab8cd50c36301401a8a05006e29fc929925100ca182c300806d08e20f6c0c18db91892013491ed239162d36e63a9875919a61d5c66a861b180a01943aa83c9077e08dc91e81bf0d41060e3aa875319ae1d5c66a8ccb0d0601943ac8cd307920efc6db8db90c761a8462481bf046d01b63a9875919a612a43ab8cd50aa2068c3aa8cd70096030c3cd879d0f3e1dcc3ba87770ff61ef4414887f0266060c58b806d189218ec1ae821a830703dc3aa875319ae1d242fc83cb076e169c1af85f1075a060c0cb8b9ca4af0fbc1eb9255a2b620f2929c3190636301401b8a7ea4a309bc1388c05006a2812927c3590e31)) (q (ReplayFast.packedGroup 6 0xf241df83b704da09a41318c3b18be327c01b8d1b045a129c60e80bd00f209420c2c03100663182058c3cb078a1d4c3ac87571aca1eec0c18aad0c0e1c0c0a083150eaa359c3428749118e1b3c41287d706be0684015860b079205640588d5b0222044c5f08065070206141d68079015e1e8a058c87b0fae1d543a987591ace169c0d0802b0eae35943a4860b07960f243548065021e2f842e485f1030e01e405887a381ae2892250c7530eae1d642508d648e071d4c3ab87591aca1d546b386850546335c70344a1821a042c6ad86a900c9060e18a81a10aa20394098402b8eaa1d4c3ac8d670eae359402587d5155a068c2a8831b094232c4015925d103100ae3aa87530eb2359c3ab8d65094232c4342818317c21f54556831b0aa2012c3a483c5076e03dc07c806500560c1c35186cf118e1dcc3e5816524ba2d7a0b2c1a30b4e03948a0402b8eb21d4c3ea8aad03062f8407d8d5b01ee128465881650056181c30085f907960efc30a853501c200240218edf01ca37c40ba8dc089431d4c3ac818317c2059401587571aca1f54556831b0aa2012c3aa8d670c0e18042fc83cb077e128430a88c922ce285c00480430f4605b45af85a706be32a40738d53181603dc07d80f91ab6019429a84cb052235843818cf90292490a605c7530eb20efc30083cb00561f5455684a102ca18544649167142e00240b68b5f008a1a040c18be1009648f403282f7052238340a38cf8942f037407082931bca314403248c989421d4c3ac818317c200ac3ea8aad142e302c00480dd052623247134c0b8ea61d640c18be10c020f2c1df8043008a37a40b68e4502ea2d7c7188e26942f059425086150ea61d640c18be100561f5455687551ace1d5c6b286070c020f2c1df86831aa614340708009229601140b68b5f1b8e302c0a3814919f2358414884cb00ca285c6ad4c0b8d9639223d1c7590ea6182c1e583c9078a005c10680d91876006451244a18f46182c5df8607081634a43d1802b0faa0f141df8039233603141648dcd0f461d4c3ac818317c21d5c6b287d5155a154402587551ace1d2430586010bf2071402e806718162d7c0c085a706be124421684a10b1648146b04d298f4644b45df4ca9834634a23d1c7530eb205941e283bf05920b340da81f9037e317c6548d930f4531463a987570eb2359430385f91c5214d46284dcd8eae1d548bc47a38ea61d640c18be10faa2ab403280f902ca00ac3ab8d650eaa181c2fc86150d32140c2988d5b024a1e8a6c9c7550ea61d646b3835d03062f840b287571aca1f54556831b0346012c3a481d5193e0e1412f83ad24be2092654c7530eb2182c303840d1952346a3dec8cb0f79060e266802b03060024413c5f907960edc06e81968307133401583c5076e060c4138307022a0022413c61502c9060e03284cd0056060c004481996be169c072914124a204c23cec82707591df66c9812b1c0d060e3a987570eb235942fc83cb076e060c3548d5b022e065a266c3cb008648a20c1c5f907960edc0cb80f702ca072c3a987570eb235943ea8aad063615443aa8d670e9218041e583bf076e13340b6868116be1b3c2d3835f118a231c3be87731032236c172871506ee1b841a28cf882cb00ac3ac87530eae35940c1879d001203740b28be1022a045c0328d5b0d8e1aa47248e771d6e1d9491b8ef7067233e20b2c7550ea61d646b383bf030600ac3ce80090c020f2c0b68b5f06be1f5455684cd0d02037407b87571aca0c6c2a881a30e920f241e283b702ca1dcc3dd8825118e04cc36780170d46082c1828c3b00ca07bc8f441658eaa1d4c3ac8d67077e060c015879d001218041e5816d16be0d7c2d387d5155a133434080df0346012c3a485f90f96236c0b2871502921b84584c58d1ac11e763ac87550ea60f2c1e483b700861e741289229193e2f8403d8a2500be01740c0865916763a6a266c7550ea61d646b387571aca181c30083cb078a0efc06e80df059a14340b68cb11aa62c243428e06830700ac3a987590faa2ab42fc83cb078a0efc1db8e1703061e740048ded232613346e682cc899b1d643ab87550ea6181c2fc83c5076e459c181869900ca03f46ad84cd0a65464e3ac87570eaa1d4c658869b0eaa1d4c3ac8d670eae3594342860107960efc8c94ded8ea61d643ea8aad1c2e060c3ce802b00121d546b387571aca18041e583bf1bca32c43428ded2327381c0728edf82da2d7a6f6c7d51c2e1d4c3ac8aad03061e74015800919ae37963ac87530bf20f2c1e283bf076e0b246e6c29300ca065c07c8be0919303e4032479d8eaa1d4c3ac8d670c0217e41df83b7008601146e68765068e163c6f68cf90dd635820c1ce170ea61d642fc83cb076e01e40cd8be102ea38da016d207075900ae0c1802b0016004c8c9402b8ea61d5c3ac8d650c160f2c1e480d9005a00ac63041838ea61d6451281830bf2002c1db83cb001a066c5f0800f0792094464f807b1b9a47146f2418383060f241e281db0415060e3ce8bbf0c16060a3cec7530eb2289461d826d0faa2ab400c80030eae359418d85510346012c3aa8d670e92182c303860107960efc005800d001e010493080c30f3a1dd43de88c902663b7c35186cf0d0610146a983db02da01c2930c7530eb2182c30385f9094612740c08d4309161154202525f8ee6) (q (ReplayFast.packedGroup 6 0x1d646b383bf076e1b843758cf905220d12057c7530eae1d646b2831b0aa21d546b3835f0b4e068401587490c160f2c1e481630f961dcc3dd887b026a17c400b80b919c1026e03680f70ea61d6430383cb078a02cc3a98759013602bc6a980e71be1026e3a98759076e17e403680f70796065c5f083bf02f2051c67c81111aa6060c55680e701361b841a3418380da03dc91c41118ea61d6403680f70796181c1e280bd815e02ce0a08aac815f1d4c3ac83b70bf201b407b83cb032e2f8430380fb01f2356c03284cb0d8a14d204dc7550ea61d646b3835f0b4e068401587571aca1d2430583cb07921a0c2a4871511b6237c47187730eea1de43dd887b10d61f442f884f9228210fc92c84211a86127424c8a251a36036c92d8033002e30ec5568319026901b63aa87530eb2359c1af85a70eae35943a483c5077e026c3b988db00da02bc31b8cd50e32348c65840af805636ac05787530eb200ac1df83c900da08dc62f82151ca102be3a9875900da026c3b988db0eaa359c1af85a70eae35943a48cd50e3236e4658406d8eaa1d64057806d0ca102c6070800880db1d643a987551ace1d5c6b2835f01361dcc46d85a70e9202bc31b87190d06354c34080b10c0e180403640af816202bc04d877310d21d543a987591ace169c01587571aca182c30083c9077e02cc23883cf07b6354c341854909f2039c556803704660712059c18100560f241df80bd016636da05ec02b0eb21d4c1e483bf00a602f2059c233167502c604d877311b61d543a987591ace0d7c2d3802b0eae35943a4860b0c02346c0588d530d061c6431b83e308e206041e88b3b1d7e1a840df8bbe816306d404d877311b620543aa87530eb2359c1af85a70eae35943a48bbf016232c434283150e2a02cc15b40bd8466317a059c2870dc21d4c3ac83bf076e0d1467c83391c6d02c605781b501361dcc46d87fb0eaa1d4c3ac8d6706be169c01587490c1618040df81f918be02cc058868122ce1c5438c86371676496423885030dc21d543a987591ace18042fc83bf076e0d0c67c86eb161102c63038601078a0efc28982cd0a1a0f8407080b1194902ce3aa87530eb2359c1af802b0c160f2c1e480d7144a0134134821881631d543ac802b0c161804023865308dd02be04d87730eaa1d4c3ac8d670eae359405e86810d0a32c405880b300561d4c3ac860b07920f2c06d8a250eaa359c2d381a101361dcc3e580bd0d021d5c6b28685196202c48a0804f24b202bc6a9860723c902c63ac8753015e354c30583c9079600ac06d8a2510aa1d546b385a70c0e18041e280b1028a144c55683cf07b6060402784a30222112205ec7590ea6026c3b980af1aa6182c1e483cb0056036c51288db0f961d546b3835f0b4e1d2430383c50e3218dc05e8145155a039465880b1081a0f6c0c0804f02232cec6b981bf003230ea058c7530eb20f2c1e28607028a2ab40728cb10c160f2401580db144a346c5df80b1037e013462f40bd8ea61d6430583c9079600ac06d8a250eaa359c2d381a10c024504027925908e20f6c059cd1b0ea61d6430583c9079600ac06d8a250c0e0f140a28d7700362ab2057c7530eb2182c1e483cb0056036c51288db10d21f2c3aa8d6706be169c0d087571aca1d2430086830a921c6431b80af228213e402783cf08e24962057c7590ea6181c1e583c501ce02ba058c7530eb2182c1e483cb0056036c5128607078a35cc00d80af828a2ab204dc7550ea61d646b3835f034200ac3ab8d650c16181c1e583c90f7602bc658809b155a154418d81330262005c07380db1aa6289400c801b1876346c05881b5037e317c026840d04d20f3c1ed818109462162058c3c9078a083204dc60707960f140a0802b0ea61d5c3ac8d650c160f2c1e4809b144a061406d409b8ea61d5c3ac8d650166356c0578cb10162026c18c80bd1875026e3a98759015e32c40598d5b104a06843aa87530eb2359c1af8749118e02c41d6887b24760f143a987570eb235942a18749077e026c0048c0509420b3434086ce81371d4c3ab87591aca150c3aa8d670b4e068401587490c1617e40888be10b920e142f88c9f0946127492c8d430136108c24541118eb21d4c2fc83cb021e01941bb837f19f2327c04c922c817b0f2c1e28607028a005c3a987570eb235942a1887b0f361d546b385a703421d2401b8d1b094e17c406085c900f248a45f040b38ea61d6441287551ace0d7c0d087571aca1d24088811317c201941888381075a1d4c3ac80af19621d5c6b2860707960f140a280b1030a2892058c02b0eb21d4c13682691876396462f40af904a1f5c3dd87550ea61d646b3835f034200ac3ab8d650e92182c1e583c9062a060c55680b10bce150c2a68d5b1a3648e4088811317c201941c083ad031a01e406b8a2501661d643a98607078a0e8413680af1876063401b8be10222050a059c7530eb21d5c6b280b10a9a346c2a18d5b0bce1eec0c18aad062a20943eb87551ace0d7c0d0802b0e923684088811317c201941c083ad031a09b40598c3b006e35ca058c7530eb21d5c6b287bb03062ab418a87551ace1a1415188c70f3606843a4860707960f14367870301d6051491d81411aa6005c2508009016206145128187017a030a0c3c02b0eb21d4c25184a724b2346c1ed9234817b005c01587590ea6) (ReplayFast.packedGroup 6 0x187461b4bef8eb21d5c5f74c018c36187463e4bf199362fc430f8c7a97ff1d5c3a9802b1aba186c61a4bef992a2fbc30d8c92805f082c0178008978f134406f80af0d8d02ce05987590ea633943318ce8977f1d5c3a986070bf21b1c15080dd01c214ca5bac7590eae1d4c6348c7318de31b463186a70cc23bba5afc7590eae2d7c6688cb90c3632ea5afc7590eae2ffc600861917f12d6e02f860b0c0e15342054b3b8fda0742594cccd17fa186c6674b099846309430c8c1094371d5c3a98c61187927d6399866e91b7017c00448a38a420b7c66148918eb21d5c6438c850c3231d2427cd350cc634ba3cbc8d31145133630c8c308743224430941839ac630e430f8d188303017c3058607229a102a032c75500ca32cc3728cb482df18042fc83bf076e0d1c2c78eb31d1a38dc2bb8ea11d1a1d543a9860b0bf2122423d816f1a7a1b9c69d416f8eaa1d4c6718ce90dca339a059c6690cca00aa036c1b12391017e3ac875500da3a6c32888db08a63a34750863100be0f241df84331b561d4c30585f9078a0edc71b80b31cc218542448ead08f6106c42788a70f8e05bc0c186ff066215a48cb91d882df38dc74687530c0217e4759858f0aee1ccc69e40b38c0238dc3ac875500da3a6c32888db08a63a34750863108661d5c30585f90eca3acc2c78577083a212c469883f091211ec1f68d370c3234e2036c3c900be0efc31b82330eaa1d4c1e58601078a0edc75084cd008e374c12b8e3702de0e8403684250dfe02cc75987331d5a18548ef84810f2d01b66e983c90796182c06b83bf0c6e08cc3ac806d0902060462086631652471a1d0c0470741133675083c9077e18dc1198dab0c1618042fc8e8d08de10f44fa8489030306043ac87551a3e1984627863b1a41017e46d860b0bf20f241db804500863a346e98ea1091e095c23f8b091d3619cc26687590eaa32145e38d4100f6286c02f805d1a3e2ca631f8c5296131d643aa84670ca1236e46d80431ba601147468e870eb21d4c30586070bf20f241db8ea1091e095c23f840507ea2bc663a8d090cc6341246dce870eb21d54305860107920efc6d588db1d1a11b421d86511d3608cc74387590eaa182c303840507ea33fc626863b19f927d623d8ea091b70f2c30583c9008e035c6e989f511b628962408ea0942f1b2c75349f5877e182c6d58e870eb21d543a98607076e108c21386510dfe3a6c7598347088610141fa8cfb19fe1bac66c48db9ba60f2c9148e870c16181c1e483b704ae10141fa88c996f2282a3cbc3cb24520efc1db91c50eca2dec57a8347028e31a23b1c175011200043b18796918f06840738317026921d600d8269009a494a434c27d01ad2166318866d0836214445448258baa1d1a40cc2f305420e3c08e4409897a0a1406c4407880e18142044815896616ac30747fb8976035a3eec6970b661caa3ebc75506521a4c36d4171835205c23eac27d04651f460938121001a0c9c0a247cb81c213623d1c35f0e2d044e08983210cb11e862aa85d9095a183a224c3d1093e11223cfc011013d1df62f88d8d031915ee0d085c3029203fc0c4857b10ea1f723bdc1a5009e16940b3477983420d6c02681668eeb00048df814e8ee70c6c2a887498be21e7c0984703808a10aa32cc559028115360068a048a87002c06581ff007906168dc81d08307060c0c2451f88aa011403844a1916210fe44187a08743182c2fc8490862309c425480be856f185429c42638b4e450438c88e3046f220c3e8409b81362d6c594814d159d026e04d8bb1029233d210cc3db08e1061e71b8eb306723a020c2c7550ea61c120c1c7550ea618042fc87010b1d04463bd87dc816718041df83cb02de00ac3aa875301662d8431d8af081670f2c914860b0792035c01587550ea602cc31d8a2719423514026807f1b3102ce015875318aa31145ba8c5d0cca0524721406d8eb21d540c08659167601b204dc14b028e2f72036c75307920efc6db823300da275c02989f480db013c0288af080571d643a9860107960efc015806d02e22d7a036c02b0ea61d6430583cb07920f141df83b700da03dc05980db23d62894556809b0302013c6b9812b1b39026e3a987570eb235941e483b7077e0f1403680f7016647ac556860b079600ac06d8a2501361d546b3811103061a0c3428d531962486468d8bbf003635cc026924b18bd060e08887530eb20f241db83bf078a01b407b80b323d61df455641118c1600ac04d860108da11bc31b87530eae1d646b283c9076e0efc1e2806d01ee02cc8f58aad063615441e580db144a1d546b3835f0b4e06843a486070bf21a046e6871911b61dcc43d88c70d9e1a8c29a8d5b0a3a147c6d98d8b017217c205ec0af03c102ce3a98759002e02cc6a98e3700da03dc3ac87530c0e17e41e583c5076e065c5f08149017a3582059c09b00da03dc3aa87530eb2359c1af85a70eae35943a486070c0217e41e583c5076e1a0c2a48111032e2f840a48d610b1e162c37084bf0e2a237c3ba886b09ee039c05941118ea61d5c3ac8d650eaa359c03680f706be169c30383cb078a02cc2a481a10636039c09a925102c502be1e283b706061854183409b80da03dc01587590eaa1d4c2fc83cb076e065c5f0809b1ac205242e18da303062ab407c8065015e039465881110dfe392a088c7550ea6)))) (q (q (ReplayFast.packedGroup 6 0xeb42f89209105917e641183ac89a30eb4417882c8927010c0628072891b06c48be43cb8c6618ac86e43c9818a027a1e2c62921ed096e24985f70919095612a83b304b50efe12084810ec50ede31789f483b723a44004187a27e1f820c1c1b1030906060d9918282db12048d740bd802a05b2059c62f0e66209a057d13f101901968a283ec80bf06bc3ef402f8a420fc2015c3bf076e00bc8c383430bf2182c015807900be124405e81d903ae18540c380b316e9017e017802b00f2182c2fc83c9077e0edc12891870686017c0578491030228943aa875318d2322c6448c650dce134473c405f817a019406f8770805f02f4032805f01c200bc0ed8008805f0f2c01581810bf2182c03c8491076e0f2412c806501c202f402f83c5005e224205ec02b00f20f241db818304ae235405e86070ec902f63fa83c9076e00ac03c818304ae019400280bc91ab0efc1db87f5230e0d0c2fc860b005601e42488187016702cc75047f58306019407086070bf2182c01580790922289446a43cb944a00aa0c1c3c9076e00ac03c8251079606043b2806500be182c2fc84910c2e1fd4594843113fa2f1c0c143cb87920edc015807904a2182c2fc849103020f2c3fa89fd165102f606f80bc8c0f017c305860708162d6e007800896131b2c35748d58eb22354584861f0c363412584c7590eae34fc30e8d06879701940708765030717e4305802b00f21244303840503061fd40328dcd00562ca48d18481079601e491487551de6390c7128eeb1dc605d43868b8293fb01943aa87530b121bfa46dc3f111af1abc42188c1914e2302266c9590c3a26120dec1af037905be45388d680cb05bc30a84cd079205bc1db802b00f2095c30385f90c2a14c43058491144a18543ac87570ea634bc69a8d3100ca3bbc353861b19860764610460180fe02044f1416f8eaa1d4c1df83b702de46141df83b702de0d0c015818100f20f2412c85f90c16124402f8601030e1634634843116511d963ab876491ab1d643ab8b08899b1334756477180be0f241e291950415060e02f860b0c0e4654205416f8056181c2fc9135030205bc28a8533030623543b884811cdd1dc62fc860b005601e4248805f165210c42b4802b00be120476c8771039e07a42a68d9091ab00ac0c08079076e0f2412c85f90c1612443fac7590eae3214643861b17d505be015816f030201e41db83c904b217e430584910eae1d4c1e586c705aa0bec0cd89fd0fea23543ac8757190a321c30c88da91ab120446a49fd80f21d643ab83cb0c160f246418c93192a2dfc03e89fd17de186406c803518f12ca62408c0682df05bc75647658eca30045f9861917cd060673082411d4105be30385f90a6206045ad818302de133628c8e948307017c1e483c50a9a082a0b7c75702de2ffa0c0c6070bf214c41e283b7061206043ab8b2922ce060c2668bbf1d4d060e30386010a1a1d5c1e483c5077e0edc7348e73030637d2594c3c90eb21d5c1e2820516523984266c2e11c2d05be3ab816f23621332603c47d1d990a3e0d9828e907f234c41f83ec97ff05bc689861b18291f7e0de8613247e1f7a5f8c62922e92f1e3ab8753178d2efe3658cce96bf0fc43368a1b914a210250bd1bb2261236e8da913091ab3b6428d8e24914b22fc452484f8ae646ba422d13710651bd639986f4904f1bd489e88d48ecb1d643ab8bf089a33ae416d8e2a83a706cc68041178fb6220c40340658eb21d4c4278c8280571d5c3aa87530c0e18041df83b700ca1c0437f8dd303a618547508ead0682134408b8297052a209c06e869b0a1a00aa268c3b7077e1d4c3aa87010682074c070811683a70f241db83c5077e1d948ef402b8c0e17e429886010b1615a43ac87550c1606042688473084219441f284050056074c33991af1da900ae3ab87530056357430c8d1689a3004c02f87570152075c5ff81d30cc2330c3538d3083a71d643ab8d570d4e33320c1c4ed0d96352a0c0c5190a42387a0b7c759181505b617b8126822f004c46d406582de374c7598ea10c5e1d5c3aa87530c0e18041e483c5077e0edc50b8615226a094c8ef8065022e1b1c16a82fb1c2e05b474a851b03020a4c6068dfb0d3638dc753850d0aea13b46a3418180be1d640c08ca5108a286c3318c0a82db44d4317805f077e0edc0708181194a0d1c50d816d0cc2198c0e9416d94361d643ab816d0dce301c67b861f19b905b63ac87570eaa060a08bc3bf076e1b141a38bbe80cb0f241db83c5077e285c30a8253226a3acc750862f0eae1d4c8f080650d8e0b540c3914880cb0efc1db834307920f1430a91df0ea60f2c30085f90d8a2d7c03280df022e38dc2c6816d184a026a032c3c9077e0f141db91e106863acc30385f91c2e14cc16d84d1030e01925afc6c507920efc1e283b723c218548ef805f0302329450d8b5f05b6385c2968c259d2a0efc1db83431d661d6430085f91c6e16340c3857519de198c6354a179d423acc3ac87570eaa1d4c305860707920efc7568733005619cc74d86510ca6114c22d8e87080a08b41fa8a1b037e347434d8a169847470c1f84c0b985e46c46884a1b8eae1d4c0158c611436187468e4c058dea4734264484597de1d643a987f503a611cc1f38c7f0cc231ea3face110a3639a20e9c1d30fe61fd443b8821108a22ac1f6866d0c32) (ReplayFast.packedGroup 6 0x11542164ea788fa20fa1f4c6a507d1235616f88d49d431a8c39c4e9b801e07e401f4e9583aa0712746c1e7039d3a1e0fc81c49d030ad40dd4e79a3220a3273bc1e7037247040e74e7385aa0a8c14e4d5d83c63572737c1af1c8939a662083f09cc31b2c3564e5182ea0222725d1c307d939263f381b88cb309040e7410d821a1962722c83107ad390e92688269c6f06cc309465b8cb6184a718c7e1226e0742715c88910f2189a714cc4303a120fe20d883f1095389e3c488469c4b011422d842c91630fd44584cdda4aa0fb2458c3ed19ba20f239ac3f524811b3613884a906be169c0d088e311621c5c38c86770d9a1cd41d64e1f86461b721d3c1a5105620a43bb87bd01820e9c09a4e178b52163a708c047001138361b782329c0f0e640cc4dfb806e0cac0a24ce58ce633943224df58d96188a6f8c0a9014237b613b80da9bd311ec20d4de58a320fc26e9c31d060d37362ac81449b8f49349084dc18a3a131267bc43919ed36e626d856909ad36de16e81d09b670b840e84dab8a2a368e26d84d49b43145426d84d29b3b083c62e4d9986821c226c9c3bb07820b326c8c2df051d36360cb80a89b170da413983cc9aef1c2c3454d078e121c042d68d069ae70b74897468b8d961a2a69ccd3905060f8425a92169acb13a48014d63857e30c26b0c55f0281357615181c69ab70b7466ac1d103c633540e34d578a320fba6a3d1fb0e75350e426841c9a7f441406e90529a7b0c941054d3b85860a7269cc67f050634de13f81c49a5f0b140e34d29896e208a691c43307c9348636486989a3f106c31e866c9a3b03841504d1b8bb61d1a689c7070e020e5c3a94d098e121bfc1b3872e9a0f0db43974d0186461b6a636c43318d933fe070829e916711f44594cfd89a6145460348b391660fb267dc3f507a933e611c913099ef10742b484d719eb136c1ec4ce983d20742673c57f0b0a183a672c89f110d338628183e499bb456c1ea4cd9a2ee0f5266bc47d18453356151912e99a3107c8e984c6999f470c1f74ccd8ce6189265dc4ed09892e0e2b98b8299730b7c63c4cb587ca32c626d84c68f271e4c41d4ca58636181a64dc47b07e1325623d83ea99270b848984c878fb60eb2398c8c10e61320e8ae841e916f22dc4614a9195220fba63fc43318bd31f62b484c898f30aac8974c7587e631be26d83e298db15a420e4c6987ea0fba632c6af0d5a1d2c1c18c6391961cea630c3fb07dd317e26d83e498bb078c0e24c558d961a32629c8b70c25314623e841b22ba0fc2627c3e107ca0fcc626c4db188b0fbc620d1a9098930f609581050f6a46ca61cc76b186f20448974c31867a0a7a617c2c5184b07dc0e34c15855a44ba606c5bb06e605c2232c46507c9302e23e9146980f0f8c1f983ee97ff0a8c34e4bf387ee0fba5f7c4e909da3fd25e3d09f09d63fe25dfc1ed03712e0e20f91d311212dd6132879c9653463c3f34a2586e21cba4fec4ed055a13148c0912e93eb13ac44e48e9a25e45cc0de48dd81ba0bdc15048d59112234e45e86ae91a30d8c11948cb910223ba463c6cb09da1a3245fc43907b122de8c784c49167106c457c3f308660f82453c75f114344fc1f7489da33e131244ac43907a9224e06e82a0912315cc264488f88fa0fc2442c677115a20aa398c6b109921cc42b48708910706cc8b54875894e21d23b9c1a30ee515ee2cd857a84c70684131487f8342473a43bd21f242520be2a588c69033037440c44498b3a11223d1c74d0f45208619291e682c706840b141678342059a39cc74b0e711cee3a5873a8e6f1d2c39b40bb834a02ea367c74f0d9d1c4e3a68712837306bc0dc41bb835e06ea061c1a5018502fe0d280be826b068c09a4131834604c2099c1a302651c563a687148e331d3438c47118e9a1c4238bc74d0e2d19de3a88676901320bc40447d3905e1f4a3edc8830fb5000641080009027208440947b790421eda3d7c8210f5d1e4e41087928f1320843c447ad90ee1eb23c8c8770f211e1e43b87868c6b22bc31a4857915e215a438c8cb10e121ae465886a9037232c40d485591ba215240fc8dd103d21ce474887290fb229c45b47c7914e1f1a3d5c8a70f5521ee45f88a08f1f22fc3c7487991a622523c0c8d30f0121a646888b2905b23444494635913a18d2309c88f0c2517c644285f0905721fc2f8482990fa17c2413c87b0be1209643c85f0875b20ac1d6476f90520eb2000c76f000106260cf81888317067c0c540c1834a03023eec1b322d90a360d9828c83a306c40e841cf8362073a0c6c19f03190f1631783c48ea71d4c41247558eaa1f723abc75723ed208e0d688688ff706b43fd465983561962400c36324390c460d283108ff306bc91847f58ab648aa3acc75523c50b2e19282ca81b706b406d40d5835a0352069c1ad01a503660d680d881af06b406b416b835205aa0b4c1a902d1066e0d3819a832f069c0cb467d8eb219f233dc7590cf519e63ac8678828b06ac0a2413f835604fa0a0c1ab02811cbe3aa872e8dbf1d5c36f47478ea61d1a36ec7570db91b6e3ab86da8db31d5c36c46d78eae1b5a0cac1a7032906660d381988e8b1d4c3a247438ea61d0a396c7550e591cae3aa872a8e531d5439447278eaa1c9a204c1ad0811044e0d581128fbf16bc912477186de48023b2c8cb0ff1182e38587068c0f)) (q (ReplayFast.packedGroup 6 0x1d1c38447f785c638f43fb525b8ce6263a92cc00f007125a6056925912cb240492d895692930fec3658984928b0fec095891491ef02b447988fd003e23da49bc96900f6251247dc685129123d647d893f126e23d247dc96511f6020447f496580f624dc4b252918e5a1a7a851c1b30362428a04bc277012e035a947c3f5130d25b64b6928f12d219a44c7528f8cc619844b249938baa1bf43a1496d932626ac332896ca51b15842ae83e2a4e70e6c939528b8ba20d2c2aa855307c54a0e1f2842f07c2156c2e985a9095a0d2a940c159126149862e892609c0f1774703493780fe01f449b4cd18c2215cc66849a99c861c524b0c43300a924160e48325038923e62638725a2da315231fc201038d034e2a9853880af0eec93c81b30362428c9438f2b25063edc4d490c30c7e083c1b882251ebe034c05689050e4a257c47e81e300ae19fc31c89008e4b06cc93c81b121464a1c940463f836649e40d890a3250e3cac1fd81b324f206c4851928725063edc4d490c325160dac1b68725077625844af81e30c7e02ac0378045217e11fc862463f83663cac01287810f0e20cc44c86250ce218fc4ae83d5217a117c06c88f90c7624124b0c1b321863edc7958f5f01a602b44b088f911fa18ec33f8900a517072493c5283836649e40d890a3250e4a0c4d490c2a51312e433e49a9a4f2089c1dd89a924254a1e0fc895ea50706cc862872524f23cac4af81e32506333444c8787004a02ac0d981b12146004c23981d70146011c23d90bea50b1e24012527f8d9649c24b0c961126a01344824725a4f2257c94181b30e4a49fc8615283836606c4851927903f24a061fd8f2aa4ff0fb40d981e3107a20b466690c4a4fb04ac802495f838a0da40e3472592be49e4113872503860db432947258e4a06cc0d881d7214549ee93c82271352194a62ec41b217d26a693c8227131b0db40e4472592be06cc93c81b12146089c7438f2b07f60fb441e877f105a26340f081e30c2a189c32990c90e4a1b2c863498d836649e411381b121463a1c7958015038a40ec4c4c1e324d640124afc1b324f206c485182271d0e3cac33883fb07da20f44168c5d0c49257631f898912ba18ec4c6463f8c7e18f431c89608c7f257c31f89a8a4f306bc0d99086a4ef155c36f47898f1220ea93ac3f707a949ce2ef8746a4e325e44d186ab135d49be353897092ef25dc4d586a7134d49b600781fd03c149ae09580269bf7158c6fd526984fa0d22933c3f507ad2e0e28c8b82a4cb0dc41a452638b1213623dbc3f10f6e0412930c5551029497e23f841ea4bb256c30d89aea4b7006448f525991ee186c481525186ca488a921c31f247d49061ca81190bba066a91fc27b06c60d2244bc61103c6483c44b8ccca47b13cc1eb4e0f898e1ebc432491d836639f41e181a703520ef41e383b5035606bc48e8003000e383c76c91d91c9e38547178d7f0256241c4848e3502b205d46d380431ba148de0ba8159124d383e0d88e5c923b06c491b800501c2037448e8e5c9af3383c7178d78a47705d4484491d8bf60f0c0d681a703520ef430183c7076a06ac0d791d91c9e38d470a8e2f1afe04ac483890902b205d40a48da71ba2247403891f9014148de00483c703620ed41e183bd23be06bc7278e2f1afe47640d381ab002600546e88e15025624240ba8e349c5f06b40d5800f246d37ce71781591be548e609580ad11e53b660d381ab1db148de0fc8038a46b10cc1ec52318a3646b2916c1ad034e06ac54a89c100fa2942915c36d0c921d541f25229895e09e433e522787ea18941f6921fa386226290cc5f70bfe34742c552138cae194c904c4b50cf9481e25c8678a40b17740ca5203820e0fc43dbc7b7108d48062a9878d8bb20d2a02bc057004a1e043c651fb8b1210ba8fbc38f0bae065a8f5c6330aee107a8f4d137227e0fbc35481d0a3cf0b0c14d51e383620b6c71451d3808603142498071239f0dbc91151cd808e10ba680c6bb1a01472635e8d00a38f155c36e51c581be14b426a51c1865a1b7a8dfd20304350c5618a86850d9d46e6229842ca3630dc4327872ca35f15941978144a3470a1406d519b8aaa158c091519385820a6a092c565028104860908005024946462c4842f000e135a6c5c46707c1339e2d585b109ad2ece03a807104fa0362015c02b1b1520860158ce6902b00ac40a47a180561e82307c02b17650f360158820869700ac307434980560f32168c349075e0d2a167c2d107720b3a1f5c51907d5461e0078e8703f201ac01e51858ad211cc2185183886645f6239842ca2f33bac5ed4c7382922c9a638cc7118e61b946355173907222e28b6d18f117145ae1eb9167a48e06ea6cec6251b3a19128afc1e3038d45262e78389244d225e4528896a2830a5c8ee4ff99ff20f6289ec88910f233325b8cac501f228ea517cab901f628ba59ccb39177a051c66f4b6f95662dc40a58b6ea26b132c2c5512d818a00ea801c7770f9d04b609686069ff306bc4184b3b83622cea77bc1e9039d06160d8852105c206124f6cb69184201f44f64ef385b644ba777c3f307d93bae679814716b13b8e3ca80869dbf488c03b4ed985ee047276ac573098d105e8af84169d9b13a41eb4ebfa2ea3ae68a1912e9c5725647154eb78c3a06e2602c73318093ace8b881bc97631b945d84ead808a) (q (ReplayFast.packedGroup 6 0x63213ac31f04ea075410548ff86361b3a47ec00d024d1fde07088fd054247541c781990a561fda47ec0e1072a49040cc87f78bae13623b2c575098d1d5622a83e08ceb089c1108348844b087c11283488ce313141e4d19d07ad07ce1b6875480bb20e444c4057a14649e402e801300ae07e40f98d3706174a2433e84bd007907ce0d992792146015c0fc805d00260f240f9824f03c2185416a839705fa0e2c86290c912da40ec2398521005e236c42186cb1182431c358873321961c6c38041f3879249e402b90a31d0e08840fc81c7250e06cc00b805d002606bc0d8861111fe4784936830b185e0c9c19490c50c2a431c01c8e9b21921b2c04983f3134e38ac4bc8921128e19d40f9838101f21fda1e4c1b324f2428c02b81f921861d941e490c5038a19cc10f8f5f20ca05a49409004879349e4851805703f201740098671049e07140f08233072a010c1e44765a4f2428c94380568ce349e4851805703f2017400981b323c23a1c11980c5252e00e202bc1b31e560fec33890c521460174009876500ae23f44bf847b217e011c712842d089a19f48d18279014523f602b876521460174009927925120ecc1dd81f504f223fc0f040578eca06cc79583fb0ce24314851805d0026015c4b68971217e11ec4bf83ed080e2104426890107ca156c47e840b073a12ec05348fd8366431479583fb0ce2015c4b6805d214618544b88747217e17dc2fa847b081625fa02bc05d214649e448e824f049a015c47e895f069123f6851805d049e015c126876503663cac1fd8671218a49e447e90bf08f6263c4a8861b13220ca40e348fd808e38948dc842d080e11344c1894f01b6186c47e898500320cbc48a476583663cac1fd8671218a428c02e9279126e101c903925b08f642fc4b8824f00ae257c0e28ead2439015e851876503aa015a4b8c047002625b4054839d0bc60c6249bc1b3218a430c3398f2b07f619c4851805d002625fc4c1847b0cf642fc13c8285100b011c0514671836619c48618473218a3cac02e83ed107a21043d2882d113e22948518079036639fc73d9279036218446668673241e078c0f881ef0cd618841c386c90c2a091486481db0d9617e486381c5038e083c1518643200a1c2c1af869909b603d2338d0a324f219c4257867d03ea34da338c1b31e560fec23983ed107a210493d877f109a24dc33881b3218a3cac02e8079214606c42038983130a19d430d894f004e1d9418d8375049e258c3318245130e20141cb839d103625c449e80f905c519c60d9847307da20f44169279218a428c02e8013123a1b2420386270c42078c0e281c704420ca41a4824f12c607843318671130d24de239890107c20f94256855b081524c601581c4920306cc308843308a6317247fd27903661d940e281c704420c748f04765a14649e40d981f503ee4782338c5df072e0c6630a874684871dfc012423b8a361312043c4f307ae03cc033c7af107501760d98fb7214649e486284810ce20174033808710463a1c06a4087897612c44bf406787e6428c93c81b307f60fd479590bd1d0e34a41f0405da14649e40d9805d07e60fec1fa8f2b217a461c1f0405da4f2428c05581b31f6e431424083ed107a21043bf882d113e4744043823b048601741148e87038a3cac0f1802480bb06cc8619279218a39fc73d81af036218443398ccd1b3a18840f1843306320714107821f00ce0174321867b1262260c1af84bb0f3a2ecc3b2801703e5225e25887b78ba61242338c1b3214649e43388f2b03f207140d98fb7218a120485186711e56003c93c88ff03f200f41f983ed108222943088229043e430c33d925b0ce6483c48084ad047212442f089368ce323fc0d98fb7218a120485187b704720fec1f68671108200548e8903b011205d48324671847206cc7db90c5090249e430883ed107a21043bf91d1114a02243368671112e08a433990c2912f08e493c90a31d2a49e40e2805702e606cc0f18897004e430c0948653131249f481d4989823a001c03789398b76488a3dbc01711fe06cc7db90c5090249e430883fb07da20f4420882d109a24e43db903b1312078c6668625218619c411486550866116c62e4989a4f2428c0d981e1038a0bb417e8225043e47823dbc1b307f60fb441e882d24f243148518989218619cc66681e303c2071430a82d5043e43243db867b003224024c4c83d0efe49e40d982291312071249cc1b31f6e23fc93c90c50902000c94d897f080e496c2338938a4b706cc86290c3240e496a94dc1b31f6e23fc94d825aa53b12bc33c529b83664314240861107da2104452927900064a6486186730cd620f44168621113e428c48e8d9d0c2a077c21992832192101c937529988b624e6114807291ff06cc7db90c509023d7c49c92991e5602b447f84ad092217d42055299a4f2428c0d98fb71ebe24e400781f90072158c09490c509020fcc1f68841114a20f443487a5038e3a1c94382a3064e4a640f0861505aa43243db903b021e042c47a8009200a096c256842301e6317c20247b78a421eda94cc2a3036624748518239243a00ac1c6839b0c2a43241db90cb0e021c6c385868b218d24e68519279036624e4795800f03f200f249cc0ad07f623f247dc94711f624e294ac00f252a4a5e19381c6a52b00e43fd8e9aa5271ca439785f30b5a) (ReplayFast.packedGroup 6 0x1ce4477888119da428e349872e9ad718241e186dc96b318241e186b70db90b2e15c8147034e06a4165837706fa2e6431d809a96af0f1c1da82528c7717ec1da86c10e8d0b2e15c8147035a069c4f282cb0a1309c428442cb8572051c40b81a706a231c4304819d09a223941658b8f0c762f648e086810d2633b43cec71517b518ee15c8147034e0b2c5c78a53035a27940ce881706a21e743de83ad087e2bb49788bd7046e134443788e5123a0ef4301863b0e5e1a0434b8bcf0b421dea165c19d0572051c40b83510f3a1ef452980e5059604d23bdc0e70ef6336427c463b85720d440a38c71034e06a41de83c719da2f6c3d187150d0a18ec5c78c4916dd2bb600d84a715bf04d4467c1590185205e0d387510a134bc45eb42cb834e0ae40a3860d078e0b2c3a884f5a42e2f5a165c2b9034e051c48e8a53035a2794000886500362ee400b80e506a218240ce81a90c1a13443ce83ad10de1ef411b81310ef62ce416591e5179d0b2e30686030b42059c0258471079e4a6c27a42b994a60f0c0d681a7033a06a41de8603078e2b1c4ea837b05962d6439786810a121a4c3488b05168e0d3418980e90a9635ac4148adf25e22d54138879d0f7a205c09a82b9002e06d41064829803209b485181348a13180c1de81a905962d6439781a7158e0dec529860d078e2d5c90b8b550a1220a41a7834d15da2c14467861b15bd233e1de83c7189120a60d481ad13aa09c42a8831b0e9e1a042fd819d076a134446788ff0d461d1a2a4c017081514260d482cb16b2180c1de83158e121cb2165c1a703522b1c1bd8a5306a620a45ab831b0aa2182c3a681a9035a27540d38ac718e217ec0ce860d078e0ed477382cb0e86026c2e7921716aa09c43398d4685971a8c6388ee70e9a06a40d689d50c12069c0ce860d0c060f1c90b8b550ce609c430c861b0c7218ec2688b3115be2ce457688f1119e1cdc3678549062a026c3408b47160a0b2c1ed85091d2b038415086c30f9520a61a9874d0e16069c0d48ac706f606b44ea8a5318e218241e1819d0c1a0f1c414870501363b9c90b86dd0dbe2d5435186810ce609c439b88eb11e2493426887150626167c58288718d2a2d1a414c70b0bf60ed441487070e8520a60d381a9158e294c0d586b70d6a2c4c0908e948a4720a44388522a5fb1b8497dc5fb076a1d1297cc1ad034e27741388baa964b069c0d48bad02922c92639c1a7035231ca518c1a7035206ac5188149149131c637085fb076a1d1463852f78622056409852f396ae051c5ec4ced828e169c5ed4a53834e06a40d58a53028e28f2638c603077a1b8439681ad034e06a430683c701364bac3728a0718e233b413892f499db06a45908603077a1b843968cf30b4e0d7c0d38ba90b9e0e243a5819d0c1a0f1c67684d111e21cf435192f325eb485c67752f3833a06ac54081ad140e18241e184a90c0e154436e8cf099db069c5d485cf071206ac54081ad140e1d2c30483c3033a0c3c18d8313196633c465392f119de12a436e92d50d461af4675873d19da14fc46552f18c1a0f1c90b4c718c060ef4370872d034e06a404d92eb0dca2c84679835f1752173c1c481ad140e1d2c30683c7242e33bc3318271095231c40d58a81035a281c0d38ba9033a0f1c1da825304ae01e49768cb303aa302400c831701824bbe3bb876ea5db03e41878c8703194bae0d381a90dde1b9c8bc46e5834e06a43728c7398e62eba73fc33d1cfe0db414d52e985420a7c1cb831d06114b9e28c8cbaa5cb4b3442383eca5c70e6c18c825897df16bc91149e393c63f725e3cbef178d4b862d791cea5bf1d9c26352dd834206940cf89c700662af296dc7c502a12a461fa8a90a5b30c9c2af81448a93152434186cea5af04642ee8196a5ab0ca434a86dea5a709f406d52d18a0a141c1a552cf88a610ba966c1b100014b2e1b88273045947d66f4857523e94b2621784ab08614b1e38d8706a58b1cac1b382bf19fd4b0e1ff81ed177e1894960c8790fc14afe257867ca57b08a47158467245719549158656a57703d495cc14b05194ade2d583e309664a2a95ac45508554ace21084272505490e1c581c92486071a958c47b193645748f552018956339c26c920109ad4abe1ea841307d94ab627d83e2a55713ac26352a98c52221a953c33f05ea3472952c7ab0fc94a8e8dc85d3085d4a8617582bd05354a7e89d88a5241d4a6e28d84c8a52f0cc473c528184a6027a3b0c76110b949f610a81b8a4f70b0c0e34ce58c52339293cc1ad034e0f1c1da80a50142004c12941818a3a060292dc5310241493e0d381ab149a03f45e14c058c5e3012920c0a51ba127f628d82db13f9361e1fd8d86a3c306b40d58038a3ab0fcc01d519d835a06a4037518788ce3a1220bc633082d44d6161869e8f930fdc6bf416382c606246b787c8a1471ef43ce4feb86be1c5215bc6090bf60ada74ac0f91c291da63b4828e97f320dc1eb49ff835a06ac5fc8a73003227fa73fc33d0e01025e25880969c5708a40e440a78b52174489a40a5814a000c0534de98aea13226cec24f068134de2d7817098bb00e401f84bb1045278e7bd81751fd508d64f180f9138108c611883bb0469262618e81c6930712044bfc3f507d925c63188de8929f0c6c2a881330a77493c06045378a7617d429b49378aaa14c2480c07b070a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c0d689dd0b3628c4340819d0d221a4c5d28b890a96039c18980b8989338d45eb8a3104324b1c3408637035a069c0ce81a9139a2aec5d785c301361d2c62486910d262c7458085950a960c4c07480b99c1615dc2ba8e0109ee152443791ff1b361f0441380b9026931260d381a915760e242e18609078631cc372859918921c425ebc219258e1a0471a86370c120f0c0d381a9029605345d7809b0dde17041be8bd7159a0d4c3898c4991b2239c5eec7390d461b725ebc1a7035606a451486910d262b0c55b80e91c152d560d381a916aa051c5eb4bb18c1a0f1c33e4baf8bf60ed43598742963f38d458f8cf0974f0f0c30483bd059a1f2c8e48d1c972338d40d381a922f12c9e8bd87a50eb52c7e0d381a925e52c2e71a81a7035232cc5c8814916151db6155876d09892bb6434868e95bf011421749018e120c662fd83b50631233e1e383b504ad23161388676910b069c5d483c7076a01e403d825718d5212613884a911091bae2a88ca48d9b038468e84d905ee0ada2a7c7330d611526022845b085d142680180c2862b146473442b985721bac3738bdc85732ec45d442199c6a069c0d482b9043205340a592f1159206ac51485fb076a0c543a386bf0d8204845628ab901fa142218ac1a9057208640a681a702964bc45648c710e12233a165c7070e8908660d681a70c1a0f1c16589dd10924bc40d381ad0596277415c8a3103522aec10c8b250aa2153c2cd819d0a92026c2e08bab110231c41de8603062a069c0d4809b18e61c1446286cc8a9318341e39217034e0b2c2a782b914620864592855103522aec2cd819d120217c43e0826b063606b44ee86090c1a4be457689a90a922e7a4d4c7c104d62b7a480c2b9034e0b2c43fc5bf174e1dee2fd83b50d7e1d1a10cc54f034e0b2c15c81a9135208643bd85bf0b822e9c35a809a8a9f069c165860d078e1d444804219834e0b2c0d48abb057228c430483c30a9615142a78ba5174e2e7c35a809b25e24be410c86dd0dbe4b5435e869117122e44639835901ca0c4c1c1887e8433069c0d689dd03522aec30686030096013c10c8ba09353069c0d689dd0c1a0f1c424c4a912011dee15c81a703520b2c55d859b033a18341e38881104e17c4471884923fe09ac3e0877b1203485c5d5477b8572069c0d482cb1576166c0d689dd146231c430483c304e21dec34086de8ef7069c0d689dd03522aec48e83bd0c063fac5d7872f0d221a4c5d28b8906260d5c576877a85970ef430182cb062a06a415c814925e22c8c1658c710e0a233e77388c58ce63bc2165c1a90572052430683c70596485c59142cb857205240d482cb15e606b44e685c3146217ec1de8603076a1d1c46786a3164a15444d48599164e1cbc34088ff0d7e1b044628b1f161635bc07f890085970b2c15c85c3029228c42fd81a9077a180c1e383b50e8e1a8c4678b250aa226a42cc8b270e5e1a0447f86bf25c61b044628b1f00f22c2c6b780ff031926a615c8a310aa20c6c0d681a90292273425482710ea20b2c2e1819d077a180c1e386071102186c4668ad50d9e1a043978c7315de0d646248b00919f06a40a48a31034e06ac5ac86b51616048407c85099c4219cc71142cb83520ae40a481a707120e0404d863b16150ae615c860d078e4bd40d582b915020b2c6788551063614240d48b21035a281c0d38ba9033a0ef41e382710952233c0bf835706b6056c0af8ca71896494c00c8c491811233e0d58a81035a281c0d38ba902f605dc1c28381129e31ac6598829802e006413a8c0882ff05fc25482710c0e0eb40ae8161087e1efc1888175026105fe138817e8ee709c42a8831b06be1dcc0bfc17f02fa05e41d6843f0f7e4bda3b9c35f0b4e12a413885510636181c2f8817b02ee09ac18881590ee50b2e28482b903562a040d481ad140e069c5d48c710c12233c1658317061e0c4c6048cb3194e4bc45ac8cef013612a42e791c103562a040d48b21034e2ea40ce86810d2a1a4c6758eeb0b42152c4d44509857218341e3875125e90b2e15c8bd9119e0b2c0d58a8103522c840d68a07034e2ea46388609078606741d692110f7e49344148c09003220bc67585090dbd20a615c8bd9119e0b2c0d68a0718e24bc441484a919dd2f660d38ba903520e241c0809b16b232ca467c1a905722c840d38ba9077a180c1ab835f194e428c775482983562a040d48b21034e2ea4304819d075a48443df924d2382142467585a10a96039c303817902611c563df843f0a9e2bb2284c6810d223bac2d38714859706b4503827125e233ba15ccc71035a069c0ce81a914a60ae40a3835113ca0b2c2f385ef0bd2152c2a28551179e2f445ec84f50d6a026c3ce88170a12134240bc609034e0c5c1898b6b171e1a548e0479d8c120f0c0d388f111ca1ce435186db0d021a443ce46b58c120f0c35a86dc89eb069c0d4837706fa2e645ac809a8597069c15c8147035a27941a88a53033a06a41658b6b09ea026c9788bd70ea212a440b837717322d6430d8bd8902f0c5c1368019075a20a421f88ce89eb294c18b81ad034e051c4f2826d00320d440ce860d078e1d2c1be8829075a056421f80c3095213d2165c1a70572051c0d689e514a631c40ce81a9077a180c40b82cb073e0c3c18d831317322f645c792f117ae12a45ac809b1ad61a8c35e8bd10b8e) (ReplayFast.packedGroup 6 0x5fc04d8705046e0d4406087990596239c7504351835606a451e81ad13aa247400d8b3119b20cde1ed8ec2859705740d480bb16422e441a9874d034e2b1c1bd81ab147a086431b8609078606743cd843f249a0eb4389831b0d021b6c58f4237834e06a405d821d958e06b44ea85fb0c1a01e403e8491167d05fe0d481a701762b1c0d689d50bf60ed40bf807b15f62d5c480874482ff02ec0d48b9102ce167c5a381a71c6a168c59c85e516420d4c3a6815f158e0dec0d58a3d035a27540ce92ed16262d6458f831b0ede1ddc060801700361fd459841679722059c0aec6e10bf60ed40d381a91c6a2e4405d8b210dce05720b3c1a901762c841a9874d02be069c563837b035628f471a82190c6e18241e1819d0e2e236447188e511ce1344187831b06262c4c58f8b0516b2026c2e7873911021a8c2a588710db5057e0d480bb164206b44ea8e35078e12a424e8b55257e2cfa0aec745013502ee71a82190c6e24740d681a702be294c0a389e502ce05fc0ae839f066e0de427a8b1f0aa208745c88ced0f46237c47088e50f7a1ddc11b8135135204cc0ac849d0ec602ea11bce3502be051c0d381ad13ca294c0b3817f02ba0de45c08377046e2e6210ece3502be051c0b3817f02ba13d458f81a706f22e041bb8b99043208745aa81a7078e0ed430d8b6b057307541294237802e006413a8b6a843b069c0d689e5035219243258bbd00ee013c6d3417f835a069c71a815f028e279410c81a90ea21d345aa8bdb0c92192c5de8077009e35a20b3c1ad034e38d40af814713ca08642fd81a9076a09a41388b6f16aa192c16581ad034e38d40af814713ca09c45aa8219035209a45b7864b17221c1415c8eb082bb069c71a815f028e0d44529819d03520ef4301815d0bce17a42a2854b0aa22f445e78b1f0d6a205c04d84d10f3a1b8497586910e5505760d38e3502be051c52982190c6e06a40ae830f06360c4c5cc8b1f171e2d6404d8165172233b497587a311b2239c0b385c717a21af46b541678e721a8c6b54165877a180c34981618e121caa0aec1ad034e38d40af814713ca0d445298609033a06a4306876f24220eb445687bf0e2a2ee40b2816102ce181c2d2815d0b422ce409a83a3179d059e71a815f043218dc30683c702ce19dc33e8b5482cf01e40d38e3502be051c2fd860d090612445e24161833a057c1a8921102ca1344472876f0eee06b40d38e35028e279410c86370bf606a41da8161017e1794026804f16de2ce43278b910e2e1b843a282b882cb06b40d38e3502be051c4f28351043218dc0d484a309522ce45aa864d16de01348df41618ede181c3bb8161017d057e0d58a8102ca2c7c2a8874f02ce057c0d68a07034e2ea471a819d176233bc13884a902fe05ec0bb83850702253c63588291615059630483c30dbe38d45ec816702ca057c0d68a0703562a040d38ba9043218dc0ce81a9258e4bec04d874b176233bc138817f09a217a42a588e519d61c643488cf282cf05940af81ad140e06ac54081a7175238d410c8637033a06a41d4830f06360c4c5858b1f194e2d6404d85cf02ce1a4c34a8b9119d6169c2a580e70e32098c471804d009e22046258b3909521934677416783562a0418d8b1f061e2c2c3048d0082cb06ac54086090d020594187831b1616340458f4165877a180c340816719e61cac0d58a810c1217ec1e183b502ca039c0728ceb194e143416680e11a3a136438486c50e8d05960d68a0702ca312c134815f03562a0471a819d043a17bc2f485510ef22c7c11b8bd9075908760d68a0702ca312c026826903562a0471a8609034e06a4306887519b608742f585a50b42494c59c8ceb0747005c8f2421d835a281c0d58a8102ca312c02682690d02057c0d38ba91c6a18240ce877919521f3411b80190f7a302409891c102ee2c7c3a783ac82cf0e8c58f868319d61a1465381ab15020c6c0b381ad140e0594625804d04d21a040af8e35043218dc30483c3077a180c1698513036a0f6c10e8cdb0e2a1ffa1d1c68106af18241e186de82cf1a0430483c319be0e8c0d68a0709460594625804d04d21a0430483c3077a180c3428683194e33ac1698513036a0f3c8fe41658d0206b4503860907860ef40b38b9102ca09b460486df163e1a149258ca682cb059c5c885a7035a281c0d38ba9043218dc2fd860d0ee633bc3268cdf0946013c0b2877710ae02fc223807900fa0d5a0b2c1ad140e08640b38b910ee633bc3268cdf009e06ac54083c3077a1f3c0b28ca705a608a46d347738e9a06b450381ab1502069c5d48e350c120f0c0ce877307471b7c58f416782be06b450381ab150208641de86030c96193c3958cef19be09c4254804f0b4a0e8c3e7816701ce33ac44280e5194d221630186090a1a06b450381ab15020f0c1de82d3059a06fc6048709174e1b3407080191d2a221458f92e901ee253a1d1c1ad140e12a413882190c6e17ec306877710ae22b418884470cee01e423f8357881e123c671415f9c6a08641d183a506b6057c1ab815b06be312c6538cf30c9633bc63881ad140e12a40d58a810c12494c2a5855119d64b5458f4c719896329c0d68a0703562a041e183c7002e00649058c0897af1c642518e42975f192437248558946013c4138855088d02e60d381a91c6a08649638bd7189205245d7809b0b82)) (q (ReplayFast.packedGroup 6 0x69c0d4814d0432182430681610b2e16540b3cabf1586192456486191db62af20b0c2191c6a02ec060814b029a05741be85c10dde02e40d381ab035228a42a8874f123a067441288e710e61cec39c86a30d4a2b140b084bf0af218c48ac41618c1217ec298415d835206b40d389c7094612a455f86491591030605c874f017638d410c8637035a069c0ce81a91462154418d80c10d024b1c0ae81490b36277497d809b0b82058400d84a702fe05ec44083a504d2238c38c8b6f0c9631ca0b0c0bb034e06a471a821901824b1c0ae814925f6026c2e081ad13ba166c34080b9146215443a78637123a06740b084a310aa22042088415119a0fa447f4161817638d40ae8149034e2e7c0d4821901824b1c97d809b0b82166c05c8a310c6e18243068ba102c2059c1e7840482f7069c0d689dd033a2eac97c84a902f9059e0d381a91c6a086406092c7017605740a492fb013606b44ee859b0d0202e4518831b0aa20f0c1de83c7076a05945d283db1d8615dc3728ebb0c9e15245b7804d1b590596073813509f247fc3dd4161834e06b44ee891d00321dac0b0415d843203049638e35017628c448e81ad035227340ae801b163205942cb85950ade2c6c66c83371639059605d8e35034e06a455d891d035a2734518815d0ed6006c00c821901824b1c97d809b0b8602e431b8161913215443a7891d033a189432d884882bb069c0d48e350432030496392fb013602ec55d85c3035a273434080b914620c6c2a8874f0c6e06740ae8165164605841d2826915ca19343258b1b17ae31ca0b0c1a9033a28c40d689cd034e2aec2e1816516460e240b384a302c22ebc58d416584e212a40b3415d9c6a086406092c7017615bc75840c1817238d405d8a31063615443a78219035a06740d4815d0b8605244e68bb1164609c425480c115ca05940b385990b2e31cc3278b1a82cb06a405d8e3502ba05240608ae5035a27345d88b230952170c05c8a310aa21d3c10c8637123a18240ce860d002e006c58c816518e6193c58d85971056215c20683cf088a10548ac4165817638d40ae8149035228c40d689cd00322b5400b80c115ca2ec459184a904e2170c05c831b0aa21d3c1e1819d078e16642f8817b09a208341ac81bf1601030671a80bb018205740a481a90b2e2c6c2ca8b1d17622c8c05c81a90c12180c30c851307b62c62060c1ad035202ec71a815d029227345d88b23095209c42e180b914620c6c2a8874f043218dc48e819d043a212441285f111022b5471e826b02f60eb41aa80c1046e2bcc32f9158818305940604237817638d405c8a31063624741e183c7002e082c13a876b03962c2c40880f9051a0b8a0bdc0b91c6a02ec5188551035a06a40ae8149139a2ec459184a90e9e170c0ce85f104d60c6c10e8ad504e205ec1c2838101822bcc585801704e9087600c826d02cf05942f8826b018105860d681a9139a18dc0ce85eb09462c6c326864915de31cc26888e50e2d05760d3815d16ca02e40d3861b17622eaa0aec60d078e059c05d81a703522aec2cd81ad13ba02e471a8a3106361d3c10c8637033a057404d821d02c2128c254849d17422eac5d1864d0c9248a45b78c7316ee0d6c38b83871b8d058671a80bb034e06a404d821d0b822aec2cd80b9146215443a782190c6e06741de86031102238c3d1816118e508761de86030dc21cac372417f8036129c0bec9a90be1057605d81a703522aec2cd80b91c6a28c418d85510e9e05740d381a9157606b44ee860d078e05f433e8baa82fb17ec1e1819d078e0ed425485f113521d1c00b8615041505760d3887f017502e605d8e350c120f0c0d3815d0292052c5d686df017638d40ae8149029618341e380b902cf19f497c40b98d02057471a80bb029605240d38bad017231cc1af859b043218dc38c88d911ce06a496392fb01361b942e086090786059c1cf8bdc82cf1a040ae8e350176052c0a481a7175a02e4639835f0b36086431b871911ca06a496392fb01361d2c0b3819d09a205f41c18b0a82fb1d2c0d3819d078e0ed4268838705722dda0b3c0bb1c6a05740a481a702962eb40d58a49035a27742cd82190c6e06a45b2801902ce1a0496392fb0172026c63986e506be1c6446f87bd105e2e9434a8b8901ca382a0b3ce35017605740a581a702920d5c5d6415d817638d40ae8c4906ad05760d381a9164a053456540bb8176057471a81a9164206b44ea827117622d520b2c17502fa360c099415d834e06a405d821d035202ec5908e35034e24740ae86e125f6026c376915882bb06ac0d480bb147a06b44ea815d00362cc400b815f8c121834205415d82ba057c0d480bb1642069c563837b035a275410c860907860674060843f02ca05fc58f86db02ce1f5c9638b051ae20d341d6417f835206b405d89d502be069c56381ab147a18242fd83c3076a253c07b80f901f62c4c5a6830706121b3429a4165835206b405d89d502be03043cc88e7087e2c840d38ac706f606ac51e8e350d46059458f894f01f203ec0bc8b13169a1ce4361809a82cb05740d480bb1642069c563837b033a059c0bf83ad069a2c14359816482ff06a471a81a70e961acc04d4167835606a405d8a3d061e0c4c5898b0516b205920aec15f035202ec5908e35034e2b1c1bd81ad13aa2e440b385e50b46167c59c8b4702ba) (q (ReplayFast.packedGroup 6 0x74a458c589086622c257dc47315f52e9636486268c17182c3474ba383ce06ea5d0c6290c5644725b2cb6521a12d6626d8b588dcb11cc3724b8f83ce2e3a5cfc0c500712e66062806e972311cc3b04b8f85b607425c6c0f723e12e260038001170f211c43286cc9703146c8d58a6e96ef04a40794b6fa18618a48624b6ba3ee02a2043c12b010d2d9631490d296b33bbc1ef4b0189d240423f1c6132276221c41c887b22e22c041ea46458fc619125aac2df1a4d22c6218847311612d36154856e815f32e4057802e968f07b438cc3ad0e312cfe5948e8096730fdc91e4b318fd23a02592c4eb07ad1c5628d871494e30fdc2758a7096430fdc1f6408787ee021a58fc57325bd0b2e165803c963b17cc2ff84889637292401c4b0b800a001c5854b198c52439a589c3f70ced1d663ac87069617031456185d701412c1609583ff05c61e240134ac3800a001c5614b019d6e191257dc23911152bce28d83f095df03747ef4ae5a08a18a482146e58a361b923b0c51b0ec208ea56ac4e909d64042565c4730ced2b1e8bb82e28bcf184c2f3918c9587031444580a1157b0e640cb4abb81ba40ca55cd2931a2520d66a18834898715cc000886509850d36239834d19b12ade2758a8187ea29c61eb925514dd18f61fa917122b620b40dc8cfb0c7a1892537c51b07dd294e00391ad07e215a441e842f22b610cc67d4a49827a05042b1803c9463154c2854a178be617f42994a0780de01cc2dc922293cb11a41a549dd88663fe2418c62d106127561a382a0939b0ca436f4143864e15640a1499387fe264a4d4c5ef1f75264e0f6916a9313154c289494f885a174c2c6490183c606ea1e4c23b07ee0f2247fc3471a3923567dd88cd8c5a3efa3f1c87b0fc523161fa8e44915b460426247df8fbe01d2442cd25161117061c58348889f113c2e0487f8df60d9c3954825904a3f0243acfbb10e718c47e0478d88624b243c648718be617d428948618bfe1814289485590760f5a424cca3170e03ec53748458bae0652414cf9d08f63e7a40bc817171a03e453848258c5218bc7eb481781fe03f452347ff89aa1ffc26c47bf8f7e3e241548fce8fff16a428947d79d721f923e7c5ad0e4d1f3624585d30bb21f2a115c22b04460d223cdc0e10f351efe15582b51f011eee8b8915b10d206ec1eb861f0d191e8e21986ec8f3b15cc20e479b85f20a723ccc2f704311dee070829c8ee70cc467f473b8a32314a38cc7e703751c5e2d485b1085d1c56000886511211c4e2ae86d68ddf0b5410c46ed8ad22b7a375c83d07dd1b962b491ac8d9b0fc4361c47318fa10c235ac3f507ae49546ab468387ea19de66e83d68cbf08e40e7465b87ee495a325d25507dd19261fa83368c7716248fd8511a40210c2287c5110bfa143a303c1e7055606ea2f8c84507ad17be3198fc6882b105496f45eb8ae218cc8c645e983ce0fd48b545e78ad220e491a842e8bcb0fdc0f2916a8b8311641a545a58b1a026a2d1d16d0d191666022858923f6152422c8d088b2f17d42c64595885a10c421985692341164e2b48433085d164627484c510ba216c89f915b07b2460c1f8457b8c5a347a2bcc1a30dd515be0d98ebe8aa318a494f44f5836623520b2c54b02c9128e0d98860894306bc8b74483833e4522223c629227911160d98000887f07e494a43e9a50610b21d6c1af0ed509c61c0857a84c70d7c131426b895609aa05fc271017d0e9618f89888413114c951420784120f0410343a3808a4ad21cfc04525310df606e8ed886f7169c3d1416781ba059a05cc39101710de61ca92d686ef157496a43598ac247021abc4bd23450d5607084d4824b0cbc09243538722264a1a8c5b723610d3e8f48626869b10cc216433789d20c6e6ab83138a323102171c3ff07ad0b2e1958140857312c406b426d86e216cc396426b895a0f8211bc50307c508762408241142d086606e829c817f12a405f84a1118905fe2c985f30b2105f6276918c82f714841f7416785f60a720b0c5ad0e55057619382cc829b0a0c95f414b84520712060c1cd02660b9471e87b88177112c1f084ad085902e637e85d50e89026e0d381a91c6a058404d80bb018205340a592fd017216fc3bd8ac4817338d405d80c1029605340d381a90172058404d83770c762ae205cc1a7035238d405c80bb0182052c0d5814d145215443a782190c1218340bd817d16de0d3c0ae85990b2e16540b38acc82bb239431b81a7033a06a42f8871702ba2b320bec1a9035a069c4e3819d02fa17c425184a9157e1934564417d834e06a40bf417b817238d405d80c10296069c0d581a9029a28a418d81ad138e1d3c10c819d02fa2dbc0bd817f8b32165c566864f157d05ee71a81a9034e02ec060814d033a02e43a7814b035a271c0d58a29063605f45b781610136154410c85fb07860f1c1da817b159a05743258ac904e2186c3038ab1069a1d1c55b81bf0c2a08120bec34f04d213420bdc0b91c6a02ec060814b034e06ac0d4814d14520c6c2a881ad138e1d3c10c8637033a0d4c38b84d111c609c4134888115922dbc251864d157d058605c8e35017603040a581a7035606a40a68a29063615440d689c70e9e086431b819d0dde17041be8161159a16641a9871711c6239444084d1094612a41348abf159219345b74161818202ec05c8e350296) (ReplayFast.packedGroup 6 0x1a7c34c9013054605fc38d8287101e1acc0de8701041e0d849098eb987660d026b9cb0120220aac2f44a53841e195a407c17f0fce1f9475c914309b61a7c34c82a30d66203c1464997956e265c7f6490185462402320c6730c8218824cbca8114a613ac4cb4d25854645ea3b3c69f0d320a8c364912f1a4a1aba2f5c6510cae09fc95f42898bd6131442e8865226e204c1448d7282ff1d9c0bf9074a2bf199c35848ad85b63352446c1a111190a26151828922bd22360d180ee8bd71464456888c82ff4c0c97f84eb0ece05fc02b85eb20d14c0e00392ff2603467c23984eb0d0504060cf81a302014bfe3b38feca5f70fcc5374f778a3213123b3c767202a13ac0bf8057000e2c7c872919f08e61a0a652c6291eed2e3641d8865000e3ada3b3cca50aea05fc02b8b8d0ece47f296bc51918092e360bf8b8ca2db18548094ca58aea3294317900f09d64c149554ca58aea0ce40bf916d00ae32928b6c17f00ae45b427492fea2db15d480887678ece4aaa652cca52319340626d8aee994b136c8ba8aefa28605bc146916d0de5060616f8180942f0ce48cb4855a59a21524cbcd01201105fe0bf8fed132e05fc80a85751701265e577817fa5ae285c27580dd079e329428d876113ea12fc0bf906920ea15c4209899723194b5e27580072606329450bc0dd142e4b5c25f817f09d603741e793070a36265c2ba857321c94b5e55b903f25ae456250bc4eb01ba001c25f83cf26024c1c28d876113ea11cc219842b25f626542e88a170b194bee2d492faa60f13ac8258765260b216c8ad9266a6071d84239919ea60313ac003919f08e61d8482592ff8ece1d924cbc997133e285c51852fd8ce6268297dc5970a151bc639986f0974b2e943199080a23318c43199118a5f30b0c93d81c90402089419f82f523cd4bde2198656a5eb17fc8e952f38ae6107a3efc54908b608a43ef8e2aa5e30a0406c52ed8e364b1c380921325d70ecc3a952e9836240e2971c63120894b7e31890c4a5af18cc82546cf8e361b3a96ac4db22f54ad62798c54a54738ac0a5828b8546078c145529f8c6243a294dc39d0e8d4a6691a86568d9f1a7c34d87170d9d1bd631786f4a3e747cc8cb51b18e3646c4963519f89d610b421884330ad2467a8bfc71b0d3d310e621917ea52b15d4602519fa33e4aaa949c631201d4a0e2c5809aa4a742cc31790aca24b18bc79d4bcfa24a2f3a635cc6b225d492e877862f21d1485e86d863321dd44960d9876aa243439431790dea0f741ec3198631225541ee892862f22411da60d98768974b18c4317907a8b4b0a8c5d2869c868b0ed430183bd068a1692908c62f2095348641c82e28d9f157428546458c8a06e2016c02d0d9d190669086409fd73fac0dd52018c5241ba8ffc005173d1f5e3eb8baca3fb2bbc802410782ea041c8d951f185aa0482350c1af03ce1a82761c1751d8646ca2f3c0070bcd47a63648bfe820f1ed408351e58bfe17dc259858d08554726932869aa38318ac87e41118e7a063408888f0a37f40fc06e90be8f130ffc0f482e30f1249aa136c69d04da1a6a8d1c69d0d361c74285515fa2be07423f6c1b30fda468a8d8c6ff23570e443a351a9858e0722690c70b1a41468e16d856f1aba07428c0c69f0d3245f619491c6a2f306c48ac516f8c5a43928b6c70b05461a7a8a4c6c90d3544f64348c5480bb0174666505989d62b1a777c1af03ce3bba826d04d01c24162336c4730cd944b682280df21d11f8e22182150fc5441e198828ea14706c48d24c3985b630e23b4c2db0ed10d961b28168a0070ab42b74ff98c52483a4f2c46113c93fae151829a9faf13cc8bd4f9f825603ca7cec3ff24d53e2677590dc9ad318b46b44ef38696208428084d29de307b45d64eef988619621fec3fd09de0f5a41ac83507b13bae31890f09dcf18c430940598886056402c83d89db718b4804485988fe216263ec433231631f42174ed9835e3fca761c7c702a922de45b8b089d7f18a48074eb9800e20e48c78eb787b2164c2634ea185b645fa350c4db2552227c41691710ce6111c31181bb07a21b2415186410e161a8274ac3fb025607a4013446b8bfa181423591d29c8b13b42634e31850a0a0c01e4e21a09a037c8834dad88fa4592641c47d1906223a6cdcfdf01be402a6c1d04701be43aa6b8d03d01be433a6b5c7510e9e188a6b4c62921bd1d8e23e87628f771eec4054d438342068c0764d2781fe055268fc3f514dd34062b98b8187ea2e02679d14514dd33c6222847d10a6106a677c85312e133b68e18a6e99d713a4279900a99c7078c8f14bb982ea2ee246bc8d702f51e4e27987ba80b31e4c02c4cdfa18203748204cdd8bc2065a3f5cb8f03ce1fac8b88bac99b708e43cf4cb381ba40f2593c1af056a2c9a653d065194b03748174ca388864692639c2150ff131c653791a9047531ae3d2880a869b0d349724c4b855a45ea3e0c7c111c93126276823a964b0fd45924c41888633ea604c2ab055240425eec4ed22f52f6e274926694a7146c00383f514a646145c04bd98f2a02125ebc55b0abe44b25e8c6cb0a420b7c46d4bcf90220a32585c007161610c25e2c2ad1de52ef67188bac8383082c0e04bb98a42041a5d8c62922b12ebe0d79158975b0aa40dd4bab886645f41f64ba987ea211c41d8ba787da460c67d41d38c56)))) (q (q (ReplayFast.packedGroup 6 0xec41d782a1059106561ca81230329291e1f0850e94874c6451ec19703321fc600881228f871a6416645b98522374a2dac00d023906de2da91ce822b0024023819282170114004410184fa08b2034c5f324a1018e2b9815080b3016474781011c2600343e184db021601a40878df709d63a0c1f183e507e64b742dc800900c605aa034c0591d1e040470987c309b6042c0d181a1033a37dc2758e8307c60f942018115072a04640348a3b098228f42eb881480d316e40b580690fe104560d181a1034a067c51489b30b7201a43b88035258e07145218a41148e06dc726410b834606840d2819f02fe04540858e83145226cc1f285b900d205aa3e1c0591d1e1f0c7548df7111a1e9442d8f7693870b0c92147f1834606940cf89b3232a453c0228e3303323a242eb857313851f0e0808e1305aa0bec1808e7b1cb637dc3e18e4d111a1e9c3d69137102233523e1c2a918d622323d8c27d0389040602c8e8f05aa37dc08087b10f6a1e94421888d09b613ac7418061a5f60f8a02cc2d50f8639ec997932d00b2384c6fb82a91c9a30740e38e5b03c604043da87f103a1016699687c31cf637dc1548e4d01be0034004932f055a3a8c31f81c9038e068c0d081a5033e38cc02c8061138e00c4514406186de01840b44059841e037c0ce8395023219d411284d5256e3a5c6d284db00b23a0a996c2d50f864cb473d532f8f8639ec16a82a3265b37dc0d181a118d603b2963c36b02e11f0e6fb87c30546350c3d487c5034606840cf8e3302a215a43e5931d06f2044c5148f9d86d64c523e1c1a1033e33fc1988e33029e1f0c3d292c724a216bc7ce52c79bee03849968379258d4cb66fb80e1034606840cf8a2902264b1e26a84db111948ce3d2888c9a6f05c469b8f9d8b6a4c720c5c385031506160f483fb0309170618e85c09c1f001c00182a103c20e3401547fd89da383c8bd42678e364b1c38085d50b52162a10dc4ed1d021fe48bd80f50d1e099c1ae821b0ffa0dea424cce903d248cc7ce4817902e2122995c5a90baa0d2a95cd2b9098d4ca630a8536a64f05d44a55325802a04724a5c93b128e1a9c4a5532381c213644c4931ca6431364295852906114c7e17881e0a63b038426b52a38e2e4a8a98dd0b92566385c1f250b98b5610842c750b785760bac3bd50b581c2471429682fb02ce400647e92d902413ffe17380dd002a4c6c10c46a5a4e21a94354897a817b037405e45978b52165c2864d659aca42d485b84ed1ffd359685c8d65200142e627984eb21714c6e174832702394c6606e8196903f0e54150433b903e0cea66ec09f19ba028a478c01303c112f625e867c903b2074478531781ba064a98ac5b524454c4e00a82f703c1202640488f0a623246c4ba80f912854c3e00282c3261b0a74921d243053d4c2e00291e509a94c26897880d227e05ea983c5610dad4c1634f86990ac20ca436e4bb380e212c40488bb2918b06bc46253038caa194497fc3710b661caa95bc50309a91446288842ea547154c3c6406587f6019205fc47b017d07ae0f581baa3cb47941f1529989721942930d2c9245e10c2907d26108a21e8421851e587ca498426b5167a2ce42ba8bbc12311fa157c2f0834aa2db0fd49574831906222528b3c4f31ff90f568b383d4a28b434c12090a4a0b308540de4c438362310a775c241218931160d88c449d6f078c0e14e11895a47926b9c1b120b10efe0d883be82cb16840b244838e96120a5d2c40f174910fe1e0843e9a3f4adc1f242638e9a098a67bc62d1dd50df600a837c992b18b467b4c7d836631168a28d1e8517072414581c4987309ec1b8823297570d8c1a04b8d8e361bfa5c4c1590f5603ba58fc6291f7d2aee16d92a294a711cc2144a1b801638424cbc1b3187123a689788e91022083c41c929889bb219441d8eb682ff13744cb817f194d227638d86568fbf08e40f0476da3862eaa350d20f14360fb2271c0070fbd13760bf899709ba47f427180dd207e15cc955899710ba219489f92cd2072185482490450a320fd464a44e3932e05fc8fe805709ba13ac27145e79576421a271c4e301ba2c7c81f44e3963e42fa26ec17f132e47f427584dd0c2a138c06e86b5209113764cb817f23fa13ac27180dd25d21372271c99702fe47f4275805709bb00045c6417f82fe13ac1a6c1b307ea45dc1eb4315a33e11cc275831485af04a4090417f82fe06cc804929322b105fe1a6876d0bce2e240bf86810a321a8c4cb86e11ffa30bc8078a530d4218a438d86b509b6138c26e87670d320b5c44e4a5387ea06cc0038a530c252e261a68519202213a41fa8c448bcf179c7f9476d869a179c7f983f51aae17ae4218847228646f46ad42898a320a221a6d16d03660fd4003834c8bcf001c2f385eb201e18a43b645eb8bd640322f3d16d0bd6179c580d00f0d4318a480645e7960217ac0d985e7201a1a848074b019ae645b2407c51903662e223b6c519036645d463e87348bd7265c0bf86e10c6e203c35185190eda1a0438d85eb09b6138c26e869f0ece1a6416b8329113b1b748e3875707ea159468a8a890e221f0409845eb82fe1c6c003889d086617ac216476d96021db2529c7352386460c1f5476d901e14645c6889d0fd210cc80882ab0eda06f43858a52901f203c8b6d16d1ff9203e0d9817f1ae61c6c0008b8d09b6) (q (ReplayFast.packedGroup 6 0x240fc81bf242634e44a585f70ba625244b683fb1e69252e48e858f263610944b6895d21e1252648e834b0816174c4c0896d0d4a43ea49fc03700ae247404c82bf06920bc40708d1d071e4c941c683910586243c30a85390bee176449c81e103f219f4205896d21f63cd44a490f89273003c009840b01b223d477f8fc512923f0a487c0e111b61e6c1bb82c324ee0d520c9c10d0132015c07081930c2a236e36e91c70aba13520c9c193021919ae0078406872726bc4c386190c3e26ac141895a83bf1b2c4a34193835e015c30a90952122064c67f877b0f320b540ee81df206614841c98fa50cd611cc23d908b008e2dac218466b80ae1dec16a81af11b61b2c849869d09b6140c3419088872714840d78481240605d482f4193835e424430a909500ae038448e890f2066148449c83930006003c0ef80131e4234747d283fb09020fbc42088a512961d4c3358733212e18ec12d905f032605d449f466b8c224974335494b835e0e441c7932720bd0e4e49c805707260bc498f838d1a390e4e0d789390c2a425448790330a420a8c848809900ae24743a9839321261b2c4d78733212e252c0ee83b71cfe0d224a5c1e112d60b5433488da8727015c30a8753072606bc49c9095121e40cc29082a32122026448e82c106920edc0f082d50b72252c4a690970e66153c4d788c30c3e333a4a6c1af2122344c38485850e36162429c908f21161814339847b0cf212244c7494b80ae03840d784d5134a268c4b392b709b619a430f867721111d4e3a387530bb61f2a1c9c1af1272185484a890f20661484151809900ae038448e895912aa1b2c84982c107260d241db81e1129a16e44a58d1b12b5252e0d79091212a1ccc3318669212e255c4a88d130e364a721c9c393263d24e60d7890f2066424430a9095013200dc02b80e1123a078c0ec8d1d06c224e479081fb069247b41c8838f212e252c399892501f225ea49cc52107f60fbc41e877f24d63b62487c2a3035e424430a9095013200dc02b80e1123a0bdc00a8819264a048c68e85dd25361454293836106920edc98983cd050625dc4b68673211e195467384ab06950ede0d790910c2a425411c827304f209341db84811f49026601b805701c224740d783b107820ee4173877b1a3a0aec19482bd064a424c48780151ffe4c4c091852d212a424412b86cb013a02641a389910c7611ec845490f80ae0aec0d782bd21260ca41e0890f0c2a05c40d786150a72425484885f70bb2176c365867d132226bc33089a6921f06bc02b82bb057a424c192832905ce0f041d886050bea18540b890950e8e19f42aa86cb099a25da089c615212900de02b803705ce0c9c3bd403780ae0384344814500ae0384344814105ee3474487852d12724c741a9879906c2044c48e81af03f207ec01b9095069247b484b91e521224224399928e9273015c070868902821e6417b8d1d06c20a8c0898129035e136c96c81f905a63b6428180f321121eac1fa8bf8921f015c070868902821e6417b8d1d06c2044c48e84d5017a4b641c781fb06911a262ac855f09a905c60d790952066424c29081438d96268a089c05702860bdc6b0811306a9050e02b80e1123a06bc3bd8d1d05460d840a1834902e208e40158279049a18543448e871f4a424484a8481076e145429090330fee23f21dbc1af0c222d7c1f88673107a21048478869114a194c1db870b212e1a2c38d90928d13015c96c8dcd06a905c698981e1001e04f20a1cd1d0ef603841c6931f2626003c0a192d909a9043602b891d035e06c4854908d02e20aec16182bf21d61a2400781f90c2a1b6487686cb121e24e474381e100560e341cd82a1021a49c249cc057123a0bc417b83490f622922487c1f9001e015c15f82bb123a00e448782f10f620d22487c0570586003c30a82bb0db207e448e8e8703c200ac1cd8819265249c2344cf3100ae06bc846817120161a24820812b057604f416181b121521854921468980ae06bc8468171057606c4854891d05ee0374344931305420e34498468980ae03740d890a9002a0bdc0d7908d02e20afc15d891d03ea0d2440c82a1028a0e3c2ac812682e306bc84681b12152015c34481f703f21e64820900b02e23cc409e812b121d1a1e07c894a82e305c415181af211a06c48548057201624e40fb81f91e624724820813d0256072492182f90d0d490e87590ed0db21b2c49051c9836242a41518b058f32015a49cc2a30d1306bc0e3908c82e306bc84681b121520a8c60e8f3100ae1e64820900b025624740b881c7185e07240f181f5027a246458290cf0a0a1a1c17882f91c3e4722343c0570f32247414d8911247e0e3c2ddc90901fe0d9e994891a8533015c48e930c82e30a8c0d890a900ae402c14c879902e10a66805829901d203ac26d82a3035e42340d890a900ae43ac89a879906ce24e4963429981d203ac26d82a3035e423402b829901ee4b1c0b890eb226a0dce2dd8373244505c607480eb258e1a1c09284db0d021a24279817112451a1e26d82a324861a04343868909e626b40b8d0cf0b760dcc1f2872f08ce05c2963c4db0546241c09289330d0e490e34e90ea853306c402b8cff215206cc8208cdf05ee0a628e7c3e508093ed614080da9f633ec423d8fb49d4706fc34f4dd38aa616cc1a54c6b808a163a1c9c393071a) (ReplayFast.packedGroup 6 0x14a441e913d2161091628a8f9f11421e9a08bc1b1006e06bc1229082811f00dc974808d036206bc8418057021a038448e8309022e3ff404787cb263a4c8428a852509b6062c85284ff03e20d2c15182bf23be07cc122c0cf128a3c920f9c1b107e610041f78f25127a20f2047c1b1006e02341848ffd035e420c0868057123a023c35e84cb1a3e42940c584f3215e07be161869c811f06c401b808d022e3ff497481af2106015c08680e1123a13542d4808f256e13ec36f81f1057e0a448ef824503e63c9420081ff069607142e985d704fa089401580a503dd07ce1f982a300ae043407084d509b604ac7cf892112261e9c0f98781097249ac30d891e848b043402b80e109aa13ec0d88037035e420c1f080cf1e4a04ac4908915122618640f984b5123d07c60d881af006e420c046810d00ae24740c98cfe819f07fc3d88040811f015c08680e109aa06c401b808d022e3ff497481af2106247485289c30ffe156c04782bf23be077c79281ff0a86010406781ee83bf04ac1ff8914811f00dc04683090d46043402b8cff23ee015c08681b1006e429407084d5035e420c48e89c3215e1ffc29e855d0ab6015c0868cff011e015c0868cff01c2135426d8569011a06c401b8e5b1cbe18448ef83470dc2498c37e86fb214e0e4c47d88350712173c39c8435086e232a0c5c51502b70fd492b411780ae0434070890e811f06c40d7803711ea420a046c057021a0384046808f05e6243a047c10d00ae03840468689048a0ecc1ba81b1006e06bc841877b1a3a0b0c4e6833f07220e34857890f028a42cc07b90b511fa153485881df0a561b2c4b589af0b9e1ccc0478079031a045c125408f83623eac03d80811206264425882b9008a122a046c057021a09141d981b1006e06bc84180e1123a023497482f3103242d42da930f002242c446d8f25041642bc365872907f6036425d8984811b0ebc0d8803700ae043407083111ffa02340c58f25229e3d740ad808f02d207c2188c057021a09141d781b1006e03847fe808d03163c948a78f5d02d2023c493424581c20e3c40f41f1836200dc0d7908300ae0434070891d01f203ec495892f05ea270c8e390b1215e1b2c499418b875e062c0f7c1b1006e3d747d5810d00ae418c3fb8169246d062e01b81b11f5606bc8418057021a038448e818b03de002483187f7008a05d485381f105ea270c0ef90ae83e305d40d88037021a015c3088d1d12760cfc07e90b30aee320a0f7c03703623eac0d7908300ae0434070891d00064c3c85790630fee05d40ef82f5254e24ec85980fd128623dc85689412562132c28890a683bf06c401b8057021a038485888db03bd062e01b81b11f56043402b90630fee48ea046c3b3036200dc0d79083002e04ac105890b011a23cc00e891503163eac0568f5d029642ac33f89650ce642b20c5c90b011a23cc00e8915036200dc0f781f107660ebc1ba8e5b035e420c72f810d00ae01e40ad804b029649ec855857f0cfe42bc49189650e1e4bbc188415b875e00dc086805703623d740478d37120d023e01b81b102b2418a046c1ef03e2005c1d9837500ae04340708409011a452c06d8357127d023603c80ab036200dc72d81af2106397c02b891d261e42bc046808f0122242448689170b9a0fec1228023100e076c3c287db0bf21eac0c5815b056603b2204c40901b224fe48f84bb0c3a245249ec7a51f3d249649e8963010219da487c689028107ce01b8057021a038448e81b10f9613549958821124a42cc0f986e7124523de01b8057021a038448e81b109b613cc8f290a48cd7015c08680e109aa136c3e58569066206c401b891d05460a447fe84270bae1fdc83191991eba453c1c792d91485109e3e8855f0241064e0e38099a47e0722043c91112421a9c4924037821a00dc0c9808703ea255c13e925900ae021c0fa895704e61854989827f04fa0ecc48e8099044a243c01b842700264c3c266866b00ae247447b875312da2544959825a91ef3cd47b489691f81109e04381f500ae255c139931304fe09f41d9891d013219d448780370c2a078421381c6899b133447b442780ae1d4c16185b91a0e109c4b690fb1e6a24fc87c442780ae03840048951084e174c58e858e92af021c0fa81c492a31f2c98e85530bb214e24a5d0471ed63f0c79b9239202113364a586cb099a269a4a6c9a312ea1a9c4d248f79f8a3ce447b8f6c92973dac7e188f71e6d24fe365872892733f14839817520911ca64908903003225622bfc7290e5e15fc2d9931c810f021c02b877b19fe247404c838b06920d8c0e1808700ae07643bd48f586c60722043c099006e015c070891d05460b0c15f834905e247b468e838f071a4c9449c85fd0c0a17d449f85530aaa4c7474d83e30b1e25344a580d911ea3e4477f8fb91f86021c7bf493f927217d430285fd123a026402b82bf06920bc468e838d071e0e4407091ed0586243c30a80370f9613542c7855b1d3624fc4a6c4270012004c248493f927e252e0098949808e02a249fc0d911ea3f1493f8fc29273247404c8057057e0d241788d1d071a0e3c07091ed0586243c30a893f0f9613543ff85a91292000c49c85f70176163a49cc91d0696174c49c494980ae0384161893f0ffe247404c82bf069247b43e5816109aa16a41788d1d071a0e44487861503c2))) (q (ReplayFast.packedGroup 6 0x21e02b8105061207cc21a813d006e0ae41888099028613b430a8086886b0ae40f9803700ae041418483110132050c27684bf123a003c0fc8e870c2a078429b90ff00560e6c0f8414380ae0414184891d12e6266c0a1800f03f23a1c30a81e100560e6c1278e0f073226742a689410d4e24e20a1c99b00ae0afc0828309123a050c00a8435069207d44a981e104f2186c4cc443780ae037408280bd1b9a4c9221ac05701ba005408282a110320e3c0a285590179050e02b8105061204f448c899b12e600dc25f861502861aa429b8994828707cc824812b1e71021e0f990ff208e3cdc09580868133015c08281c703f20c2418881f3006e12fc3cc829b027a02641c886150a6e050c0f884ed21fd026648e80988623185436c42b980ae0c2415c855d0c2a1b6a184c1f70576071a15cc4db020a015c15c83110ab6154c2af86151d360c240a1c03706ce07c41ce84090286411a204c0370a3a4c421b3c03720923ce41fd8c7086230ae401b84bf09b6041402b850d0be617fc2d88a4707e6102c00781f90c2a0784298839b073202f40f88c7120910c2600a80dd02450ae60828057123a0ae40c9829a857300dc25f810500ae247415f834903ea0714015822504fa09fc30a931303c223c46b0800f099a486c2ad82458bfe102a082c03700ae0b5417b82f9020a412412290470a320d5a122c0570622091417882e7123a0ae2082c311048a015c17882e7123a041415cc2c30d36071c0e481f524c9041601b851b0622015c17882e705aa07cc01b891d0612003c0fc82b909da131442e87b3020a04a401c928724d23a1a15cc30906220b5401b82b9098a21743d9810502520d9c74d42b98622015c17882e703e600dc48e84db09d643541f1928705720d22184c05705f20bdc17382d503e600dc25f813d08120c2479b440983e600dc27684c510ba1ecc082812b06ae3ce21bcc53706df04ac48d431180ae06bc16a82f9212a00dc17b90330a3a0d5c188909286af07cc01b84ed116d0c4602b81af006e0bdc819831109b60d5c1b3c3f318e10d5e0d781f300ae0bdc81982f9212a00dc28e82d509b6131442e87b3020a04ac790800f025222f412282f105ce247401f81fb06920b0434d871f212e153c848431180ae06bc01b82f7206607cc1888ab721110c4648e805705e20b9c122869d05820d2417c81af212a00dc17b90330a3a07cc25f83e305723c8409e830982560d9a15cc24500ae0be417b82e7006e12fc00781fb080614dc0a089a312aa00e430d82851341091602b82f905ee0b9c16a81f3006e06bc3648245212a40cc28e86af1186463c26284db09d64224125c75707c5091602b82f905e20b9c48e82450586092c0fa86dd0692157434f83710391092e02b927b048b015c17c82e70db107ce0d88ffd0c2a091402b8ed903e60b0c15d86d8848b07cc0d88ffd006e015c1258331052a09148f690151fda18542ba90130a323014807424580ae07cc76c82c3202206c47fe861520261b2c0d88ffd00ae07cc12582910c2a3b6448e82bf05760d240fa8245052f24c40f0424b80ae0a5c15080dd1db207cc161901103623ff401b84bf0c2a092a0a1c51902850a5e02b8ed903e60b0c80881b11ffa00dc25f82f705f2092e7ef90130a3a1b2c99489a2848b404c0d88ffd006e12fc00a8fdf0a6e14744d141f384960c2415c9013048a06c47fe8ed9006e015c0d991fd1fda14740e381c903ea07cc14b82f123b20dbc1b8869b20221b2c4d1897d12660de40a3894683e7015c14d8ed9006e015c06e83090572404c12284bf123a064c1c881f2861306c430a8ffc8573091401b824b02fe401c14cd28d0db9092e14c8ed8848b06c47fe8c251db107ce29b81f18d4a25320efc1d90539066e0d786150d964252086c1af0362420c02b83b72626078c0fd8f21011b0fec313921f07dd00de02b810d036206bc01b9083011a0aec1d2877a811b06c401b81af2106015c08680e1011a42bc1618298822f14541f7408f8e160cc40d886110ad21bec37990b2811b045c26d808f011a06c401b81af2106043402b891d0d0207c415182bf06ee477c7fe819b21621b2c62a88b5117221e43d680f303be429427f81f3130a189c31083db03c6262c0e28675144a42ac31c89ac83e704a40d881af21060fcc0678f250036007c481828112b1077e0f882a3036200dc02b81af21063ff408b84db011e066c8588c5511721eb407981291072023415f91df07ae0b8c1f98f25001a07fc01f419b821a015c17d852d0cd634720c5cb0911860fd46674117811e06c401b81af2106015c08680e1123a4c741aa91c51a3e145446d90a507ea0fbc41e915b07ae07bc8b3408f811a06c40d780372106015c08680e1011e1dec16182bf215e477c7fe890f022e4294279819b03160d520cdc037036242bc7fe90a509e6015c08680e110e2066c2ad818b0ffd066e01b92e9036206bc84181df1e4a07fc2a180411f56066c13b83f51249045e0d8803700ae06bc841810d0ef63ff415f82a31a3a4ba40708611022e1f2c26a856923ee136c27d824503e60f84067843308963c948538f9f083a21343d441f38362100479281f30256244407f8908848b24744108346822f06c40d780372106015c7fe82c3215e0a8c08680e1123a145447b91e509fe13ec08b83f3048a3c94200834b07de) (q (ReplayFast.packedGroup 6 0x184c14686e90d1d015e8b98c54806f06c40d7805700d2420c043803705760c7c0e34037810e0b540d88069006e023c8588099019e136c28c84c510ba217c89f88bd10f60fbc35783f30d920f840728357215d039621981b1035e01a484180570c220b0c34d81c90e16193c10786472155033e04c80690362023c85883e307e6021c16a81b1035e01a484181f3006e015c28c83ef1086462c46092e70d5e42bc36481ee813300dc0d88069214a05fc0478087035e420c02b891d138606c403490b10db20392047c08f00d2015c04382fb25d20bd40d881af210607cc01b891d038e072413d82250cea477c7ae8e0d06e2418c0ac8929126a146c49786bd12661a6c34290ae811f01a402b808705f60bd40d881af21060afc8ef808f006e07cc03481b100ae06bc84182c3215e13b415192e9189231c442d83f30f4a0f8c7cf8d61019e3c92047c0690362021c02b81af210600dc0f982c3215e13b417d92e915024292043c1b100d207cc01b8057010e1b2408290af09da0264151808f11721eb441c918f01e6131462481290a2a4ba406e8123001a3c9459c90a5021b4a344e64099810e06c40d780692106026419681c6813301a40d881af2106071c0e48105010e0d6403481b1006e12fc02b891d05360a7410c923f02fe4ba419f90a520c6146c859809907c615d42cb899e820b01a40d88087035e420c01b8057123a0b0c98791e7053a0864198800725d249ec0e490630a360cb491f838f071a0cfc859857523ea46b40ba847301523eaa074c27b0415023e0d881af00d2420c02b82a305861a348574087806e07cc03481b1011e42bc2768057123a021c85682a1021a001c0bf80dd214e429497483e90176146c638845307e642ac33c809925f9021e1988069036200dc0f9808f215e13b402b81af2106247485680e9053a0a8c15f810525d2021c08690a7008e01148318fab1eba05a4240917b02b239a43d4892d0a2a1f142138173029d04360348037036211ec09f408780d200dc0f981b1011e42bc2768087215a03a408292e9021a39a428a86c701720454853813f99a2418a08ac4312592177c8aa8490821b06c4034848122aa3eaa082c1b100d200dc638876107f6120423d8f251f56286c85340e980d206c404390ad006e07cc04790af09da015c003817f01ba42949748c710ec20fcc239847b0132429c36380b90861023e02b8087036206bc0349083006e0b0c8f381ef0d36059c14e84db25d2001c856823b0ec2217c239847b10c6429c047843081cb07cc01b81b100d2429427584bf215e143c365899a810f01a40d881af2106021c02b82bb0c7e3c940e3832b216207cc01b84bf0a3208641bc92e8813300dc25f83e302860f82043c069036242c40f98037010e42bc27686cb133602641518c551172463c973409992f206c40d780692106015c48e82190536064c9748d61071e0e443438920810f06c40d78069210642c401b84bf00ae247416191e703de08640c98d6125d20e3c29b840880d300dc25f8057123a0414043806906120b0c60e91e7038e1e640e4923f072218549948099053207c40f784db06cd026601b84bf00ae021c03482c30f32041448e91e70612071c14e81c9247e4ca430a838f02fe307409e903d0812435a034c037097e01a404c80f7265102660348057010e06bc8198799057a18548e381af00ae021c8198799057a0b0430a9095020a06cc2f382a1066201a428a8037123a424404c834923da425c94a905e813306bc02b808720661e6415e8615212a0a8c00a81b30bce01a428a8105006e12fc08683b7262607ec790843707f61774298929b233649bc1c9406980ae021c0828037123a06bc0d980692066179c3cc80bd05420a8c16082bd071e18541a490950a32043436481f10bc61d1a034c0f700ae021c08281f3006e06bc28d8069057a0a740bf908901323c84095891b024a04fc282869c8133015c0438069057a00dc28d896f078202640f981fd12aa0c2c4d0861b0c3a268c638832f01d2246a034c0370a3603dc04381f3035e2adc8448069123605042b1850507c501a60b8810512ea03dc02b81f301f2250c08a819b053625bc1c780e5263201a4497419b810e041402b81af05460b0430a909503360e740f886950495066e0828057123a0d2498b83b703f623c208ac09900ae041401b81af054247dc1c7899f022a417c2b9908a82e303dc0f981af1e4204f41b7409980ae021c08281f3006e06bc002800f002a0a747909033057a04ac28d813d1235021e0cd81af010e0264819803703e6424c27686150a3605c438989948337026401b84bf2651050e2a980d58b62143204cc03703e606bc043909309da041402b80dd002a02640918515098a216c4348b050546066c346409980ae026419387988133015c04381050f32015c06e82d306c20a82043c10503e600dc02b891d05720c241888099028613ac27690d507c6021c00a80dd2336002406a81451bf6383c74340d58c2a015c06e8015020a00dc25f9325024617742984087857207cc01b805706120c4404c814309d613b486a83e307ca12cc21983f30c2210d409e808700263f0c75390e1226603544a5408783e600dc15c8057020a0c241888099028613b482384351e6e04ac09e82bf123a021c266834903ea0a5a266c105122200dc25f839d0b75) (ReplayFast.packedGroup 6 0x37fc6c08e6303d22b5c52e80e71825221e30485fb0786069c1da81ab0a620c1400a811e903f000443247e3834e06a45818b8b0292051c73c476b835e20421a2c5fb06891d8e0d681ab007200ec0f183f3030510460f18040856f001400386151dae06b40d383c7076a399c15b92811bb90ade15b84810ed6133215bc2411dad09c60d381ab0fc5077e21e854e817f3b3c70086f31d75014e0d681a7017e077c138805313b602044f84271835a069c0d489cb0102271a0efc1a70352014403e804f156502fe05f804f0ec502fe0d681a913e6014c4e840998132185438a82710132221c00980bf0c1217ec0d681a70c1a0adc1be80e1229614e41aa87cb09b615a40ef8489038e029415181dd1a3a0cc438942b78132221c05f8e2f036a17ec0d681a7077a18341e383b5035610440038043068208cc244874702be1c04052864f03ba075c1f09325056e087440f8d791b3e386c444843b1c39207e0d381ab0a6a29cc52580ff151114d629a8cb701f62e4a29ac0fd01f22eda208c099027e221a138c70f0bf6180c2c588870e2a02641be80bf0dc238bc30485fb035a069c1de860d0c060f1c1da813f008608cc244874702be1bfc8d880a50c9e14340ee81d707c2087440f821d0bf6182429a8d7f035a069c0d481ab13fe222445b841100322a1c5258a3315162a2426082708823282c2088a10916f30442088c16911306b40d58c0f1506006450448878132221c1be8888916b146c2908edc914f148475548a38bf6183424581a70f6248b466180f91785077e0708099017e06fc0ef45439b86150c6ba4887817e02640d381ab1112005438780df023e1454443488991123852450c52106dd222605f80991d561484443c8370999210630485fb0a72183424583b507860c1c6ed8dc31baa37ac6f1847b114520de717913f106e31846ba48379c5e223c1f783fb1b09150e2a18dbe906b122412980a4906320c415189969063338c0e3481f9c3a19fc762480788fa372a3f1c2fb02391e161e181ad078e06ac0f1820b23aa060a3bacb091182105a10ec3f51d09026604c80030eea001c3c2821d1cb91e163c287748f6311f42408ec88f0b0f1c1da82530bf6183424481a703563a2c74f8e1508fa08bc5338b7b01f60dba10ec1a70356047408f82d50a2a087474f4775835a069c2fd860d09120f1c1da825324811dae0d381ab227e44dc1f891310a2a47c23b1c1a703522bd403d8ac08ebf0fb43adc001108d1cee1f083f325c91cd6006803a813302fc2fd83c3035a06a41de860d078e0ed40d5848904a649e439a82291d163a7c8ef8dd11b4e18c423d824115ea27e4056804f1afe02648ea8ea68e6b17ec306848924f20f1c0d681a9077a08cc03884330e6a002404cc3c7076a094c2fd860d09120f0c0d683bd03563a2c74f91df1ba218c423d809904823a9c0068a6713f2006c6bf4735877a0f1c11981ad035201c421985fb0c1a122493c83b504a63a2c04c840d81be1032387c5fb077a180c1da870e8e2737e471a91991b4d10362fd83bd0c060ed406e870e845f0f0c1de83c7076a1cd205fc3bd078e08bc1168713017e362c206815e8e6b09048ef441f834e493c5ca440d835a06a403880430e2a06cc00183e509b6362c1f986090786069c30683c7035600e4102861503b21b7433e85b50ca21c6c30a85fb0c1a122c0d3840d1d92378c7768e231c823ba423e86cb02ea2f22206c2b70c2a103424083ed1d162104426883d10d21854318841f0ad203940ef82a31d4a3154755440d8bf618342458ddb1bd6370c6f3847b0d96148469841b3835a06a40038070817f3a1438983c7077a08b4025822f041e18240d681a90c1a06ac0388003008606cc46786370c1217ec1e181ad0c1a0f1c106840d07ea122c0b88dc91aea376c96181ed13d602fc608472988fa0fb238ac5fb0c06163c0d8471382860ef41e3822f230e08b2387c34125051bce279819a806f00dc7144065806e0192374c03710611b6e01b873a820f00dc08346bd806e2ec2357c03719451aa601b8ee68d4b00dc6d64695806e1f8a346c0370e691a1e01b91528d0b00dc3b1467f806e33ca335c037158d130e01b84c28c8f00dc38a4639806e229a310c037152105f601b817c882b00dc20a461b806e456230cc0371815184e01b918c8c2300dc9544551806e15422f3c03722c9177601b8bf0888f00dc22345bb806e314a2cbc03722c5158e01b8ce4816700dc059454f806e44e22a1c0371879133601b875e886f00dc3ad4435806e4582213c03723650e8601b83a0882f00dc8ba4409806e221a1dbc03722750e4e01b861286f300dc4444001806e00021b7c037228d0d9e01b877486b300dc8d3435789020fc2188c3c3078e08148f0430b806e3b0a15cc3f704310a662fd860d09210a5e00f89be8497372c6ba8dbf1ae637720b8c1ad034e05c210cc03719b107ce2c4808e83e3136c0cd41b3880a00ea0d8c09b077a0ed41a341af806e1daa0cdc037234905c65bc817113ee02044ef4171835a069c4644143886603ca09fc5fb035a069c30680130912028208ac569020b0cc404d40f3806e0fd466c40e5877a0ed404740cf8912029204cc3c3034e0ef41e383b503563a7c8ef8dd11c2a18c423f824118a2299c07d8b7a811f0d0404d4087806e105a034c037107620dc41c881310fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309c0408b6c82e30c042118053076a1cd40d381ab01ba047c13883c702360df412886090bf614c46e8931d0fea05c2180ca050e69046e029809b035a069c1de83c7076a011c3cf825306fa3672029c1ad034e0f1c1da873506fa014c1a280530e6a03741de83b5060216241a382a1116e1d8c006811b0bc91d8e6e883010e6a037445b888900a616241da83bd068e0a8416a8763119706b40d381ab035e18e41b787f322620744040807f1afe007c4d94763916e222439a830100a6162406e83b5077a0d1c15082d50ec522de39a837d1cb9222639a837d00a60c040d380dd0356145408f800d1cba17961da83bd0b120d1c67f835509b60a8c0d681a91afe38d42f2851f1b4e37e4443d17b0fff1e9421b45e586aa136c15186091d0a179472782c30ffd0c060d581a70e6a0c0428a812105f63a4428c8eaa909706bc3f9422f845e3a7a029c5fb0c06014c2c547cda316105a180c569060a3a42029ce8b01321cd406e837d0ad20f0c0d681a7077a18341e383b50356477c44387cd04a2374423e805308320c044258515227e44dc090811f07da0b5400681d11afe007400f89bc80a706b40d4843300a601dc6d34887876a0f0c1de873506fa0f1c8ef80dd034e06ac008811f023a145426582d50ec635fc31c83f307ee0f8c7424807866234723f1d13f06f11f5e6ba83ef17e60fcc1f18dd88e6b023c73e4661835a06a40a18070860b207c264421da32e1f1421a41f387e618e2082c3bd076a07ca072c8071cc9023e1e1860d0c12023c082840503ba039400a821d050e069c1da81ab0cc2145409082d5060a471426d81af00021fcc41d83d71cc633a46c04661811e087431c40e5811e041410e80df034e06ac072811e868b011c129879e84b306bc61b424b813201da047c10501be023c00681ab034e16d416a81ad0072078c08f828707860ed429683051c5e0ef41e38e4f23b20aa43eb40e58a2a18e2047c6090c1a102c08280df011e06ac0d38003023e0a1c072408f850e069c1de83b5035609641258121011e029c1f1430188fa223c8ae841884970964180810501be0a1c1e181a7076a06ac182852d256e047c008800d078e17ec306848b0c120f0c36f867d0d82198412588c884b30c0408280df034e06ac1a2852d02424adc08f800d04b1128e22983e084b30a1c1de83c3059a0b541e3820b038e1dac12c43458602041414383c3034e0ed40d583050242039607284cb07c50c662818d088603041406f82b7802a002212cd12f051e0cc404d858904b20aa470583391bdd09661e183bd078e0ed472b83391c59092e1e383b504b217ec306848b0f62221a082c1051d2107660f28718820b07640068011002a0414304860d0c060f1c1da829904b2102c28683e3043a05c41258dd883b3076408282870c120f0c1de860d0c060f1c15b817f0a1a0b3433e831909da0ab43f18caf1c72390433983e5060238fa18cc6030c1214343068dff1c0a0f8c1f283f3081647840f184471c060c06229870e856f069c0d5811d023e0b5428a84a3035e15a44089107013507760d681ab0e6907660828ea4836730247274105836607640d581a70602048428a8319023a077435c8615000e06b415b80390076078c1f78105108e399c76b91bd0cb2073c66d8ddc820b0fbc627884307b6450c8c5869d09920a8c2b4810505190ade304860d056e102c62683e283bb001c0d681a703560fcc01d83e3056e136c1fd8e6908e602840ee43198356069c18081210a2a07640d986090bf6183400a8011001a124420586bf07c6198426d8d871cd20fec0eec1dd1ae90c060ec81b30c1217ec30683c7076a0c041a28011001a0964248840b0d8219f43308d8706322322330c60d078e19f41e1820b076a09640b88dcb1bc635d457881e91832198460d434583b2069c0d58345000e22da1a2c1d906020b540d983c3035a0f1c0d58889007200ec0f182050d820a1c1f983450bf606b40d381a9077a18341e383b50e1e0d04129851f0e02027c38d8491046610b40e4843307b60a8c897880d101644dc43c889f03a239ac73686418c521902444c60d078e19f40ec81ad034e22243cf830116ad22261e181d906020f1c10586090c1a102c2fd83b504b21244465888911930fec6ba48899b0e18342fd8491078e0ed40ec830104b206cc18cc3c306020f1c10586090c1a102c35d86c507c6136c18c83e7110f0fec1e183c7041635ec6c7824117d630046424319835a069c91689ed1cd2007c0eec4811b1d07660d982870c1217ec0d681a70c1a0f1c0d585311112048400a8887000e076418c81dd23c219f404f815f07c6136c4648d8707f636546ba8d8f0a32120473448c98c1a17ec24886090a6205c46ee8deb1bc614645788d110cc2345a0d9c287068a18242fd81a7035606cc464888724b5232630485fb078618341e383b5080a232400a8011001a0874105867d09220964465c1711b96378c6ba81e918322f9c3328c109193069c0d58287068a06cc08e88b78d8a047a444c6090bf60f0c0d383b5035614c418281208367180c304850b0bf60f0c0d381ab043a222429886dd0242468c34c82d505461c6c897880d102244fc41c88b702fe3b4c67d8c41086606cc6d848b79d7a355c7604889800a06b40d5860d0c12101401d821d0c06142c1e181a9078e0adc30a817f0416) (ReplayFast.packedGroup 6 0x10cc6ed89711bc5094e0288117014e057c12880e1077e18540008853035e1fcc30483c3256e1b7c1a182d50ad20be40d681a7078e0ed412980a50a2644c41178ddb1bc621cc8b443bf822e014428a84cb03e707cc1f14303814e057c08b82f9063206b40d383c7076a1dec3cd82d504a602942478dd085f309442fd860d0911094607085fb0c1a1624931931d04a210a48e6849084a301442298250822f38d408b8e90842f32c41ef4117842e0be430a8319078e0ed474f82531cba045c1df8dd085f3085c18c81ad034e0f1c1da861504a60be472e851b06de0efc239924085f30c640d681ab0a3619fc1b783f307f611cc6c78431000600ea10bc5fb035a069c3068603078e0ed42c5861504a612240528e8b0632026c1988573061637420afc3bd076a057c39a41b18fc62bca0afc3bd076a179405380e1077a0ed40af82f913a9057e1da85fb014e180c2c783bd078e0d1c1298d1d05aa397408b8762814f029c1da8615077a0f1c0af834104a6045c04d415f80a206a40d6851f1ba2369c71a81b1017d045e02881ad034e029402382170842057c1f040a78e1e185402880a707c60fcc0008847022e014c1e183b5060617ec0d681a70c1a0f1c1298489014a107c6e840a7877a0ed41a0809b0c2a17ec0d681a70c1a0f1c1298489014a014c02881af10220f0c1da83030632140c053841f1b9636fc6ea8bc51bcd133e26783e4891f041c71a441f8f6217ec306848f063206ac20f88a301fe03ec53a451387860ef41e383b523bd13be67b841a868717ec1da82a10d8e1bf43a242998256050e21387ab01d9014602881431d09092e219819a842f06b40d3800b013d07c63148392833b08f421841798c560e4a05fc319084e1f1c05f405180a23a12096c1ad0352092a028c05102f204b418c8e35033a10a42b48835036305646fc419d80f20a620bcc05102f2011c6e8417980a210b40bbc4730002211c4bf412d825a369a0a7c51b06dd04b602880450cc101460288e34822b0c647008ddb02b202fe0ba814f022a20d2028c34303620264028889d01320c6421b878b0002214c0d3819d035206ac6b68e8b1bf23a6421d81590d5e18b45738abf00aa28d427784f1083609a410b817902ee1274096405181320d0c028843b1d4a1bcc6fc40518c12180c28981ad0352380476780bf02b213cc02889d283633a140f885fb0c06369c0d88c6b0cc10d0e0d681a90496369a0f8c34300961e143508e8b1d0a10ec0f885690f0a3a2c742843b0ce23ac20f8c1f126391a867458eb11d2215c435047c98c5e186a3c2c343111222dc23987c90f0a0c641de83b5068e34741b782f9114d1f261de83b50e6b0d1c39a47858f0a38d421a87c5036215a40a98df3111222dc23987c8916f011c93c47c99d0a06bc3f98001108e222445b8cf9008e06b40d3809f00161f241f648b786860ef41da82d511fd222671a878506320ef41da83471ba2026c2b4830a8feb0fdc97246a19d0a3ac43508da68f0b0cc404d87850bf6180c635856906320f0c1de83c7076a163c0238e351b4e374441a815923b11e1674281a9035a01c41a187851cba38d419887351a3a0be467f82a307860ef41e383b523b21fd46d3483582ea4b6c21a47f580a618242fd853906aa136c443478586621cd468e82d5039606b40d383c7076a094c3b19279013e11cc00587c925c91d8e6e88c431d3d1cd604d85fb0c061632350ce8b087619c6319859686870ef41da83431cfa1c5404d856906320f0c0d681a7077a0f1c1da8eb11c6a0ce418587691ba2477c0238013014206bc239843510221f141478d2706dd17961a3809a8b872d64263459b8fd20e82067c5fb035a069c306853303ae033a299c5fb035a069c30683c7076a20d223fc055081b1e3c21a405180a22ba21bec00110750c660298e14862318a4350427180a60f0c0d383bd03560b4c14e8e191d6a394c6fe82b5102d094602986090bf6180c29984cb0d7e0c6211ec47306dd080e28d8b8683131dfc21b41718aea0c120b1c4eb0ce1052626d8354825f07940dd411b9096073a047c47f0c624bca029c11b1d16046c029808f0086069c20681ab0006047c28a86191ba1014e0298da6811f014c08d8099233a369a029c17100a6026c1de83b5011e00441a0837d0622069c0d5811b081a023c008811d05aa05c41e183bd078e0ed48ef8d7f1c9e079401b408f9ba217940b8811b0132014c07b83c3035a069c0ce81a9077a0f1c1da81ab011e09441018d6d23be35fc72781e5015a27bc4e489b513b227a44f3859b06b605242e1825f047a058c0c4812f190d023e04782708bcb05c404783c3035a0f1c0d5800d00720814138c37d1cf905c608d80990e6a069c0d5840d0392014c04d8291023a00446e8811b0132069c0d581c900a6026c39a82910242145430c8e8a8237014c0b880030c1a046c2fd8491086105c639a80dd06fa046c0d381ab023e047416a81710a2a37444658e5c83bb46ec0e8417180a605c421484730e6a069c0d580dd023a0b5408f851504e20df430485fb035a18340ee803907e614c4202931d0a061e141f68e751ce2210c4608b0882e3014c39a81a70356037408f82710c1217ec306817103ba14c420283db263905c639a80dd0356069c08f811d05aa145408d837d02e20d1446588c8868b0fec6bd430197ea)) (q (ReplayFast.packedGroup 6 0x37c873817f21a2037486180070a0a141c48580bb0632161c1f483df0e121bfc38f8691101e477436390f49217410c06f90e702fe434406e90c3201a41b400384db21ee1d9419c857510be1f148cb87151ecd242618c83db0b0e10ba0cec3190b0e0672483c2df1207185487a4757849a0782191c3230d761d5a47fc44324e923ee1488d128f3f389c01344b18f3e12c405448f7807e00e425d840491eb4b0431348f38a2a368c1eb48cf907233d2465c62d08721a32464c47b1c961aa21eac3ff03da0f52460d1c310722e9a064c0c900e122de43484088c970fd43258c408dd70ffc0f6863d0dd520262c484d68f871f2c1f4931c832f0e740cb47498b8e1f0a0ccc199085114263bc804d0a111cf6141867c85cb0c340e682e48e6b068c2d080e70e91173e2aa87348223173c04086690221092639e8809049122d619f8709072e0a82453c00300e90e061c085cd0319228e90e8273075e095a444c27701ad210627f83e48a771944965865487570b745de43a98aaa06aa028c0511a750e9e1d383a9075604d629d8134906f172c24c8880906b06842d38e4306f5208614192888333175c0cc481781f20c3c0994815833e127403e87d78b9a1df20cbc5e3032d1f4625b815e8f871aac39c47b18f621f0c52f80ff14b51f0e07c80fb17f91ec65b48a4101fa2d8a3d0c75116e91e6e1c187388f1b14a426c478586c20e340d44763a3724b3c10484a28e8713ec0d54735895a102a38ac45504e11c4e3f18d56878f140c1e344b189623ed2387cb551b211b9e25681aa8dbf0fd479e46a183ce0fd4793467583ce3c2a338c3f51e45198619c8f3a8c771f8c1f6460f837a491c1eb4195832a0662306cbc7213642842798ff68c1316042174603a17a436419c90668c0333ac86784ed200d17ee56a90d48bcb4084154910c8b830d8c1a083b30459150e82f85339eb2085483640c3803a030a289c327027914460ac8834814f047c093855f014d07f60fd81fd0351132e281841a891f154c298448b8ae2179a1e5c3cb22de41ea20dc41b09a9113e00380050145107e8dd81ce80a301444e1441b80a24792208c0511ba50fa602892a287bf014493043cd80a21e321e3c05126150f0e0288510877f01442e0419380a2064a1dec051241d0ed602891768697014497c434980a227921a2c0511de50d0e028863a86430144227422b80a208aa18cc05125a108960288224860f014433a430380a248fa17cc051251509c602883e880570144015425380a22082128c051102908d602887a0845f01443e8420980a2183a0d9c051245d06b602883cc835701441a541a980a20d220d3c27f2511057e03592d2827f088414181c4825b011c104411587b204168ad840881cb15cc2cb40bf823e029e1908144813718c42f3409988fa106a028c09900a21c52029cb71162101460538eab063238d402881a9035a147c04c83bd076a14840d7863907e60d1c04d8569094602fc02980991d61014e04c8603077a1cb40d7805302f2380a029c5fb076a029c04c87430c12014c29c81a902b208745a986e716a102fe6de81791b69026671a80a71d56029c30480530bf614e404c80bf01ca011c18c81ad0786069c1de83c7076a22d40d7836f0fe611cc05280a10472004c64991de81cb498c0708104817f01440d481ad0132147c05380bf014e182402985fb0a720c640728175035a069c290836f0c02233c5bf40e586320264053860900a617ec29c8deb0a421334213800106de18e489f918b08e60fcc0678ddd098a136c5c38003063214840d681ab00761f5a067d2630b12001c218409980a2033c096843308ce02640728ddb1bbe18b430d40e5814e000442980e51da23b9423e862d0835039608a84cd0f66000442385fb0c1a122c053860900a614e418c81ad034e06ac5dc852102f600bc17082350c3248b41f980e500363614007803a822b029c18c8e471c7638fc6e285210c5a314204cc04301324672067c0a70632033c7238e3b0a420dbc23d8e40817f36ec6f58e0902b202fa067c05300a2094421387ab099a0f0c30480a7045e140c26d85fb0a720ef41da8099022a0be4129813f000e13642b480cf05a606cc1838cff0662057a0d9c3c3077a0b4c18c81a7035609c40d98816819f033c0e242f99b760be477a4253a27e0c642908253060636fc6cb8b27106e3722181c3190a42223c745425386321484767888f1bcd04560288251045e140c6d38ea5014e02640298319084e1eac266913f086a1f140d787f3045e136c0d681ab05f214840bd802f04a60fcc072811505c236cc44784110a850be67048b2722f6395415181c884a70c640d681a7035605ec01783f308e6029411c8c93068a002c01d4251845e136c0538319116a109c8c584c51d2108be053860900a617ec29c822f09a60c6405388b5099a44fc6038050845f029c30480530bf614e430180512442001430683e3081647841e186dd0132001c2c58355078e133c23782510392081409f822e84a30f0c1de82cd0e361f0a117c3b500a6029c1e183070c1217ec29c841f1081057e1e183bd078e0ed47278ea523b20ad438941179ad23e22053c0a702be045c128805107860ef43068603078e19f4129931d0f96140c28a809906060b4c30a81c50a261afc0f18533035e000437f87f310a61cbc0e78655045e) (q (ReplayFast.packedGroup 6 0x247c7f3905509d6417248fc91f1fc613cc827491f89da13a47f0491d81f603f45cb490995462a743558a7691e72c3c5a286ab169522ee80d9027203231f47f4458d8b1a10a245bc1a50342274a446c73f0dba0f0433e4857870a0442338c82b07ee19c2415cf2303d2421233ac6751e11171e3a58d468b3b17142e38c28865f159419786dc88932f941c1837f17ed0a5e2ce85471056215c224401d803a0a5c506401d803a00645434807911a180403f8669100e3c0c0f48b66911b30b40e68cca900f0e1433481111e0607a43d84601943e27844df8a01070e03e408841c39b26070a2fdc6010bf643aa098c0e7026109260e68248900b171c610438987121ce23ffccfb24aa31a23d4c2b518aa079c59888ba8f07112c0d546d7a60e4ab436b416387ea058a38acead0eaa44cc25689088abb15741bb8e1f053902e668e80b90d8d154612085508ddf140c26b4509825a011c18c84852371122e8928f3488ff0fd40bd442b808e0d0a206c4ff035509a645b8c5480e709a4284407180e24b8403943b58452118444e41cf85524aea0bbc7530dfd05461548686828712b425d80a0821307c42408c2282070fd406cc8f318d10166242842c80ab073c74183f5099a44fc1f6805502863a2202ace9d00aa384c02c85150205016606c8d7d00b2073c741817700523a3c0d0819f019e38cc75783b51cf6201c1b340d9839e3a0c0d181a507ee036202ac1cf1d0601546d281a3034a04246be83f7004624743c384731c4a07c474b410980523a3c02a8da501be03c60229194810b037c2938139024501560e78e83034206940cf80851b9e03c428a8e33084e10dc1b787c70f1611cc0a880550ad210cc21d8e89008e10aa081c1a3033e040a078ce3301e2136c0848e7b039e3a0c0d081a5081a247c744410980523a3c084835481e303c46fb440d80523a3c0d081a5076a10dc757878b12c24642042c1a1034a067c7198427099a10dc3e387950f16054404280550ad211cc23e843308523a221dac1a1033e0ce41b341cf839e369408481a1034a0f94219847e85df079c08d41cf82120f8c1f2913307e610cc2338e891d2e18b441f814388f63a72084cdf709b603c6919843681db037c20d40d98312008a014cdf7005224847418639084e0fcc3d5888c80c706840cf8062812b0a8c377405b8c66122a014c5191d5218540148e4d0a323aa428d8e13034606846fb8715028500a6014851b1c2614544908e83034606840d283e307c2136c06c800d1bee03b43b8805b038e02541f389cf006228ca04ac0590ee200342d881a3034206940cf80951362271c4e8810909560ed204ac0590ee2068c0d0803100d612dc0908a37012a208a02dc20f0866068c0d081a5054606fc078803d0f5201ac3c7805b1b4903b66fb84db034606840e482a30ffe03c206cc02912423a0c1f183e10b6210cc72d851b1c26145407681cf038a072496c8121244a068c0d081a5136228cc25b828107ce036404a8a36839f35f44908e8307c206840d287d10ee20fec4e740ed8a323aa428d8e130342069416a82fb05fe0bbc73d828b041e08946d2840d00b500a672d802901da1ffc0e740ed92423a0c6fb85191d52146c70980ed1c9a1ffc0d181a1034a350c07782a309b6071c0e483e51bf600d43b889b081db068c0d0871503764a94076471585460aa40b38e7a8cb3011438a41cf9bee068c0d081e303ce39340e382a301d900a66be83f3034606940148783004500a63e2878f07e6396c32c80290ab6073c74481a512423a0c0d083e5226610cc02a8da48cb335f40f181e51c9a071c15186591bed1e9e008914a8cb3068c0d28d4300461e043d341cf8342067c0318e3280530fcc0d18d7d034a00a43c387f30a36384c0e780111b9e196474e41cf87e6068c6be81a500521dfc41e83ed08e61e1c3f981cf0472102c74e84bb090211ec6e788051d112236637888c924b16c40d549238c6611f424549219bee1ffc4904103899a1ecc081492189d6223248fc43b08fd24760d181a50046389c590491b9e5e18b4799491987ea18ea48bc2df261124561fa831091af1b2c29082df11ad0c46240831086e701dc1b9865683af038402841d583aa075c0e2491387ea18e2400c47d0d0507561cd830904e606a41838225100200ac14d81d512bd241e318925e920702b45ec84cc903f05cc28a8126861f18bc1c94131861e03f409843bf86c20efa405c29517551d862e984ab03550fa6022834287170e2c0e481c7063e0c0a0cec4db07d20674879880b21ce207c855861521e243d428d823b0db61d8442e8667117a398240fd06d201a0674879880b21ce240c0be85690ae6207c86e4903800e0fa440590e71f124b34101481f9016439c1f4800709b62e44218480ba01a067487980e121860fa426d881f215643cc1568907182a202c4348c551205207e80680e121861dae16d876b18290d361fa923c833b136c0ce90e70a064344070834d218506760ce906c898b207c26249118ae6243640f84c6833b0fa40bf90d10a3605c487b819d0c8e4372485c3db23a5067600380bb033905c628d817087d3136c821906d01be439c1f490dd0ae6131c42f884d121611ec878490b99ee4bca1f4d04301be439c0bf90d101ba430c806906d000e136c1f490f3055a1c5c90d8755101f221c7b343e9a086) (ReplayFast.packedGroup 6 0x2941488295045e205c268840b002e01ec7ef87b1009601f47be81e71ef501f602984f9062e059203dc0a50d763e4402984f900f6039c388807c8d770294025873d0eee20a40ac8f4c89a3029402084d10d7601ec7c8804b0e7b1cf454a920d14991cf647080e71a5501ee02984f901ce2b044e8807b15e91aee05286bb0e7a3e4402984f901ce01f655a807d13951cf6052804b0e7a1dde02980e709f11cf64148fb102b239dc7a546bb814a1c447c886bb0f611c4602984f9010201fc07389c68d77012c05286bb0e22201c0f380e700a63bea388cefd09023ca235dc0a5025607b40f480531f4513467ef84d10f61138638d869909c21ace35987008ceb14fc25a44e18e361a6432886b909c118062cf8710896b1d342cf84b489c300cc11183b30e361a645d5835509c21acc5c645ed8bfa181423645658e0e1c042ea858b0bfe16ac32884e784fe19f2039c07309664a62270c5ab0b1617dc236422b86d208a4115833f059112d6413924d0e2104c629f8130870f0e6c015425d8e021d04061c67d0c0a1b7205ac5ab0ba206aa039c561080901367d68f8f18fa3eba019c89d01862e342d5917f0e361c041b080730ca612d434c83290c6e1a0437085650dba1d840d586a30c2a19f439e86bb0d7216f42eb858704ba09e414280a5070e44d414a9251102e08bc019804d1f22014c27c81a309c2139c07381110e9a1c4446c88df11c6239c3de8881016a271c1c489d6816b02d424e8133062e2b6227cc26309f22f0403d8c8089f301f403f8b7c84c7286430089fa80a721dc4de89b3010226da026c67509c2139c02580e700a62aa45538a9513821d2c026405392421d2c02980ff090626e424e8a7480a726cc52b8a4d009b127441a404b80a628bc07f80fd145100ce05286e11fbe19d4019851b00a500ce19486dd0d4612d437085a1009617b429f85470a9600cc53289c1009a098a025c1ab0b7a012c1e784f88ceb22dc48e8a4f01fe29da025c7b1080a11b40208777009619d413181ed13c62f4a088cb4316c22b3457e8b150706044227cc4f912ae16842cf8acd01fe2c5227cc4f910ce21bc43688e70fa6238c388895512b2256c3bc8b610f362c524adca270f36280a4accc4701fe2dca4aacc5b14421de45a84565913a030c8bf871b0e020d8432984b50aca0a544aa48e58242038a2b2c71b0d32155c2b085650a7a17d444e80c3171a16ac2b48701066201cc25f8653086645fc15186370d021b841c38291226a0cfc51e9251106e162c15e812108b6114c212825d050609e4142804111ca0f548cf9031043a3d521eacfdd1fc20f5478348e58eee014c45b895706b622323a4c7491e2522365c090068e93406c1ea8ffa89a319d40f68ff2870f1c6c44e80c322fe1c041b0838686a7255c1ad40c3913a1c6c32984b50d32030c2d585d503561b441a9435d9e3640dc1ea90568187227438d8653096a030c35991b0818717d444640738e361a6403987070e021acc1a94073a2fe0d8438d86990ca6030c28a889d096a0ca431b86e100e616ac37e925109a20d541488295067e06a41418279050a205c4a68121106e1d2482085150f6221ac07f80fd0dba291430a835c8e9314544a683550e361a6431b86e10e9228bc43581ab0b7a402c470892114ee26e453a8a7d0e96127429f883491c3039c48e486b8a7a15843bb48378b56174c8fc4817a35e159409288fd0bae06aa3a4c355129a048482045c98b921ee440b8a3f145a1aac08845c98b92239c6b78749031a020457f47778eee03fc07e8a4d149628a427b8a568eef28bc3bb85c901f624845398a7514fa1d2c24c88348eef2e545c98b9b09ef171424c874d1069134644e917f06c21c6c1c3c653096a2552061c89d0e36194c25a869922fe0ca431b80730b56030c3b08253035617542eb85d10e020d8492886dd0d46185433e873d0d76097413c828512aa1b8414a822f028222dc80584d101ce2d4c57c8b3d16222b141c38b71022113465358a7914be0d760e690a8818745fc38d869900e61c6c34c86d10aae15842b2853d113a16ac32984b50c6e1a0437083530e024944061867c86b706840738a8915522a9c54a874b0e2220dc47140c384ba0a0c13c8285116e255c0618d1518b62a9c6198a2116a20c5c00f804d06b6039c65440c38e9a1c4446f88e111ca21ac3bb84f7018628ec5758add15f2068c1ae831709a20e1c5a940c381ce2a2453289c114be013425380c2916f353445b8d4f18ae30ac6468a9d168a1d341ae8317070e371c1bd407386522e3435986dd0bea46c2019cd1518b62a9c20592230066005c5a880731441171e18685c692af16842cf8b5092ab3ae433e435386a64bb24a9c82b03ce3c9a3f1c4810c5e1f8c1f842fb85f614b405cc77b0f960d541bb80b88583174429c85fd0b1d0af615e82c1035125362eb8a4292971624214494788a636bc2514945800e10ba4a1c6290c2219cc8e549418aea47cc3b2493f9b16119c71582290296100420191cf006a3e7403b476d87ea1a343b68392927b01140a584e3197e0e7a49dc3f7119118ee1fd863a927302ec18c83e4926b002c02180c519b924ce1fa8ccc926310ec2a7484985b62122497c4bb07c124b638d83e1113a069c328492b8e36194a458c8b123f524a60508abd0145249e00384ca924329fc07f8a58923f)))) (q (q (ReplayFast.packedGroup 6 0x3068bf871b0d320ca400d80730dba17d48d580c0830312a40b2c5c50ce9030638d8651006645fc89a869900e645f4194801b0dba17d42fe83690e0e030422d92eb0459044656c8ad713922b6c56e8ae10b8a12640d284b481830d542c540b5938226c44de89bb09ee271200ec71b00e64c148bf869922fa0ca436e865100660074383842100fa0d542b2407da2fe00cc1b4871b0d320ca41f185ed04520b2200ec01b0e361a648bf832900e61b742fa91aa80371c6c34c917f065201cc36e86050bfa4c1432880330e022e34115801b084220dc11b846c803745fc38d8699065200cc328807322fa1b742fe85f50e022e3498287710ad214f41978433054618dc34086e1016a03041d9822104e609ec13e8bab00820d54148894d0b1604840529189084a01f41ea81110036059400e80e700a63e5c8cf8f92803b007478c91a11e2d05960b28bfb0d5630b20b2c59d01ce05943558a5a803723cc0c6818108922b644e48ad3156228ac00d85c8831b2c343558b36830318745648b4116ba067c2e684990ce90446088835315ba2d3c30e8b2e822330ac685861d1a9101f629e886b00961ec403e895706b6044203ec07d121104464468ff703da3c3a060c0b522fe1c6c34c832900661944039917d0dba1c045c6930504561dc42b48331065e10cc1b482a30c6e1b840d483bf071e0cfc09083e30bda033c060886b0096060408883051ee2056480b4111822241e20c0c2df0ecd04460c08fef13ea41da060c1af10220a3481d40b5a2fe1c6c34c832900661944039917d0dba17f42fa8701171a4c143b8832f08660da405a80c103520efc1c781212091030615183b3044209ec13e8bab00820d54148894d0b1604848c4835c816b1c6c3808b8d01ee47dc34c917f065201cc36e85f50bfa4c148be832f0ca210cc01980c10766088c110827304f609f42dc8041009602941518bab06aa162c8c480b50e91030638d8701171a03dc8fb860522fe00cc1b48699065206a41df833f00960f8c11585ed0182033c0af80d701ff038c50d40c18e361c048bf869906521e145c691f7014a00cc1b481a9067e0efc2f680cf117602d63bb8f4f02b23e82039c71b0ca245fc01983690d320ca435186d1045e02d40d487410e022e3419883bf0f0a0e3c2b485ab0ec21dc4039858b04a20d240d591c507c612dc35c812500f613447ef8053061614d41fa8ff080e745fc38d8699065200cc30a86510da208bc05a924906d206a43a087010ee22e342d58761071e1e141df83750d4618dc34086e10b7a1744039820504c2098c06082490a7e04440d085a101fe06345f18ca11ace02043a8849b0fad06363a5873911de1f6c4408477093606345ef40ff998a35146448739103a0b92060c53f0c0223644738d6f1c7a1ce413280c1033e03fc0c684b505ca11dc64540c18e9a2b3c5f080c1179509963a68cc7162e0304669426386d20ca40d483750d02049407b82630c0223644738d6f0e7234d45ea8c9901020632131cc9717a6357c42b8d3284c30da419481a906ea0924130830d04c61ce45a58c911aaa354c1af82e5103606843d0426391d623b4926881b05ca2bdc1bd8c8e84c3332c5cb8c6710ae3302124c0f7024908161028c2b17f62d9c07f8132840b059439c88eb11de49343ed86011866300c5b68301184e03fc1c04165986a30fc6148c3b15c614fc3a680c1893620d2039d17f0e361a64019836906521944368822f016a06a43a08b8d0e0217442de85f70c2a49243b885ab0ec20e3c3c283bf06ea1a8c31b86810dc201cc060813302621ce461a8a63187e30a461d854503460812098c8eb11da49343de8601186604445308131180504ce6168b6717da215c60f40c18d461b840b281a30182005c00f801908161f445078a0b142a284c132826281830c5c124826102661ee44738739173a03045c242618a8a152c5e64249862e0924130838911da1ef409985450a9634aa130c3171a6a322c66385450181092618b824904c202040c687d90f7a206c09982e50a8a152c664426195fe32846488c9f0e9a152c24d873484930e2442b88ed0f7a04cc2a2854b191905960b28a29145a28dc42b8a3e82cb09840b28a691546215c5274165834216840b284e1049214fc554885714d509860d08a991536299c53a8a9706be198c13085c689c3126c556885714d9092625a8483155d059627c8a5080e745fc38d869900660da419486510da208bc05a81a90e822e3438085d10b7a17dc3c287710b561d841c783bf06ea185435186370d021b8402581a100e6057c03580d7002e396423680790f620f3c07c81650492138427cca5714aa2934132c49b0ce909265548aa514f229ac54a82650cca0922270c0ff0a7e29d453e8a7b040b126c25a416594ee2a7407f8a4e81f30c5c0b2891d00fb2f3407c8cc880e700cc8bf83690e361a6419481a90e021dc41c783bf00962e342d587610f0a1a04270805300e63a8c0a587b108da0f8c1e7840b002e01f2039c22d040a119c3d88073008214d4338801f0d4113868bf871b0d320ca4380878500660da40d4838f0ee20efc268c0a5024208ac03d8f7e845f113422b81ab0b0e1cfc5c640b5806609cc13e827b0442088c1d9871b0d321b4430a86a30ca2083c8bf868109c20f3c231845d03561cfc3808b8d0ec202d42eb87711756) (q (ReplayFast.packedGroup 6 0x4b3c0b0865480e301141e686b9125e01c21e6c4fb09fe0f343e54383890a0e0a0b0c37102c1027e04f85e109111c56251867a8e2742a41208fbc8e23037c29580110322029a378c55b0aaa0d52373c0450ec51b8e00392628d4313fc12481ab085e174c35040bf817e049a36fc5b10e851b7612984d28d771aac36e83b906524a42355c69d0d561a6235cc4fb04910d461a8898d0e591aae1b6872c8d43001c26c45e38bc61d12345c50309a519d62598404807f003401f440d8aa61032200c27b11a103360058401019a00ea2e5c2df0b9519c68c085b719c119a61dd827b1dbd19760d5846589fe11922edc5db1a11193620081aa8c3b180427f894b0dce0f821dec92719c20ef411b40db9252036c6f683b31b19180622887828bdb079c1d545d78ad2294a2e9c5d10bb210a202cc04700b1173622e85b48b97221460a45c987e6362a2e3c5bb18ea1c4a2dec7251b81147628e82b509da1c9465d45b98a0600622dac40107c1169e23188408b432bb4204459f8356094c29584d88b3b25c48ae8c9a88ef214c23b458b92a607b4415457f85420d8414e4565842a3d922a5d0e70c5643ba124c5830491115e22b844d0355151e0d584710ba210a22a2c1e90c4902967a680a51f4914f60fa81f7035114d60238453128e4b3c1f292150a12143227cc71f0d3508ee5378c75047513de070842a89c3146444744d18a4218820c5c2e10a42062a0d3c2a305aa1dea0c3c1a7030e31820a4c3d70a2a0522046c1ed0119130628a9262897b0d348b992b4897711f43af4277857a0e5a045c003007e00e404582770ff512de3198f62896b03842bf836d186112c628c84a98726463c6f444a783f6050a252c51909da131224dc519170d12661208ea10fde394224ac4c1083111de41d8c9488db08547b4445b854635dc47d4031806216d2035c06b1a5100ae193802a88930c9c0a24425863e0c943bd43d588060f8a1dfc69f0cae136c91a43ad8e46194a1d3c481005d0e5e618829d05ce06a21c7c47b005d0ba6174829c87134b24217845703550e1e240875e870b001c89987551d5a1c5c2ad8383890e06aa1c0c4fd0a4a134a1bdc5750c250dd6276868e86d30624013435f9d022ca465d435d83ce0a121adc62d25e501d622d8074850b0a145d64353901a44ba1a7c57302f90c5e2cd8bac86172cfc72243018c5a10f407242e589da16ea142c3ad0fcd09fe0d786a884df15cc7224267996642f2132d2b901e9098e10a868684c3001400380c5126a0e3c04f425d884e1eac7cf4251a28a3ee2124c57d035508be26d80190bf508ae15581a68447090442c422187f607a443c834e840b000c003812283670a7c1c5829c834f07b40dd41a5802212c20d1c267003106860228714833f0fec36f418d80062eca0c0d22b0391059631786f082bf0e34405407f864a01fa042c00d0109050e0098756826b16b443f4133961231543658df50d16398431384a50b3e0e0c2a383f1081219742e586e318c504c66c584670452052c4108654822312ec01a92f081530fec0f4879f18c100f6002800701520284088803d1bd904962ab81aa8223001400381431be103ee1548fa881f305fc80340e782fe433206bc17f2149030e2e990b881831f3426440a5842a3efa03dc21521e1014e14081a8809f0a1425e403d896e0f82019c1af1c6d007e12984d8803b0aa480540198066006413f92bf22fe00cc00c827f0e361a6419483690352014c1df838f003e12f400e401f8066069c00c401d8e3645fc01983690d320ca400c827f0352013400f805307220dd432686370d021b8433e80c30bfe125435186152492007435c822b24a200f43d88121026604c47a9804f00f61cdc39c8669100901ee61a8c3f0b3a19d2027cbe915a2013c4f440538e360972026c39b071a1c0200fc1e30066006432683dd22fe0da438d8699065209fc0d486810cfa17fc30286dd0d4618543a086b90e022e34198833f0ad208ac928803d0242013403d8fdf09a2078c0208053061614d400f83f51e3d013609081e3008202941ee894b009a030478a81e92071030602980c10a6a007c1fa80f8809b01340f48efe809b01347d9401f803e14d2060d251009500f609291af001a00f205ac5db235502065c685db236101f638385d50e0101ce255876103662e3200ec19f034a276200dc38d0055006638d865122fe00cc1b48699065218dc34086e100e61b74197917d260a18142fa853d00360e1c00e80c100fa116c3b8808100323964088929b0e8e0e5c09087b11fbe3d4c0ac902e80ff09ec90540198ee2006405a81a3003e187406b813501ce171424c84b500fe288a073cb4101f6350203fc1a30b8a12d45ae8c9d0b42039c03f83a6826b2d3c6ac80fb905e1f041bd40d7943a2d246a88d491a5a129c3a680fa816b02d425380d714722a7c5508a9d15261d4407dc5c51069035e25381a50c3a2aac5528165152d00663b88019016a2a1c5478a89151a2a140d28180810309f40af80d70352002c023839d015100660d18771031a4a6c00c8d0d141a342c6818d0f18ee2ed43a885a7010100662d080e70032284c6888d191a0a31ec5dd874d01030e1407d881480331d4400c89f71416277c24d83850102283c0d185c501f61df200cc26f062e00645bc84a9026906364e78b3316562cbc59a81811659) (ReplayFast.packedGroup 6 0xabe28d8045047f00045c342138002126a101c453259e46e42b484730b8504862c38938814b05cc090402d814a080c26e802d008e3d942c492cf1ed23d9c3828550805b029410184dd005a3d7c0f38f5106160c5c108cf670c523da2016c4dd1ea213740528203008e079c1858f67091a3da44698f670ce63db40f38da900aa06e40dd8e811ed6084c10882a3055e059c7a9851b017600b48e183f107de11cc1f9843107c6161c18c402d83ce1fcc44c8e8d0c4a188c11f83f9005912360f3849b0c6a1fa48de8f5303760254246430b808e4b3c2b4830b0a123daa26ec0a5040613743b7804712a606bc3f381e706ba3a0449b90c10b72431a4aac2dd04b1254e805894da36e15423b7c4f703ce402c0d787190fce0ad493e90e70a1243aa26ec203014a1dbc0d787e7097e14d426e893783ce0d7493e90c2925f0aa4131476f814a080c0d787e70ede079c93e84cd0f0212fc49787b101ba14d47998e95208524be0d787e703ce49f425f853520191dbe0d787e7097e011c50d91570a6a079c93e819d20860f8c1f9867e89bb24bc806420384063d84052820309ba011c4588f6489bb080c26e8f611ebe3d442758759855217a226ec2030eb23d82101c0a50406137449b804711621dba48ec91d0861137610180a509ba24de85e893586ba401a26ec047259a20ec21b8b25097e079c31e84dd11df08bc8064203814a13dc10190cf008e1dba459c1e507ee2304097c7e70fe604ba3b7c4270f5610d43c7876e814708e4051476fa01622cc873822f0ede2c9c87548b3888615948a8476f8d9e08bc6924203814a011c9668203050e1d6413387b08c6b126c8de8db28aa316248fd84ab19f9029605285511f6e16c61ae8f7e8aa302940d787f31d1a3bbc775835d201d0efe31a876e814b02941df8fb91e9a079c0d787b10fce001c93e87631f7d11c62408550877f16c41df893111de162445980b1096a11c43e549318396185a497c1e724f90efe1df92cd1253219422984a307ca0fcc490c4db0ebe175e2eb84c6878f219442383c71eed16c605288e08957112c2d884530b12248400384aa82ef162407088b30dde05da492c4db164d24862c486ef24c6176c206491d886611cc484c19b1b420dba052c0a511de240647688f5800e22c21d5c3ab218123ce16e81e7006d23be7de8eef21d123b693188090a2a136c1b7819b08e610cc4a54177896a22d40bb40a58eb223b40d787e703ce02945d148ed877e4b3441d88ed17b63bbc87c48eda59a20ec00c88eb89b6499a473c6bd1f7d1d660f3875891c7006487c48e1a1a63bbc7dc40a5814a1efa1dfc1e71dde06bc7b4807b1c9102960d780010e321f9c41d82a30372083c052871b077d237e8078eef1efd1d660bf8758870b115402c838491b318a41d048d3a2e21842468c64d07c114262848018917724dc02048b78c521a523d8c1e70eb306bc38ec7190fe60a8c0e882d5053919161ff84468b171d5422a8ead04122b7a1d5c1e721da0eac8054539842a19cc3148644877b162c3d843af877a1a2a1a2c381075e17cc38e834508e31afc37f43af80e611c21c8c747075e0e443ac42cb859614e436e48b38b121f2c98e855308a6174c30e488d89e62c9a0c1c1e707f6061c7398182910b18c42e3488182fe419a2b1c4330ac521fe233892c90ef18c43e6486f8032136c2624731a3161cc2436c79912024c4a435c63322f1219e11581ed07f623d242cc3fb119120be318882e90af41a43cd861a906f037c3d3459f81be167a41ac2df16991ea683480e10f3620bc8374133856a079c3d48dab026520be23d87fa905710cc670482988fa0192413d1c310a222ca410c2df0add207623384929037004c8a5481799ae0e4a382d1c303e116a62d48704902b0aac2b7480b8552245a403c2ab0e3120160008847086e456c1fa92af0c3516f615185bc8ff70dbc3f7d2450bcd1f861fa8baf0ebe104c10c47db89b609723ecc2d504b11f5e46983788fa70b7c12c464187e610cc320405b88f6016a3e8c24100d91f3e22f83e08f9b11ec0d847c1a31632c457747bda59a33ba23bc00108ed1ee61be83d68f430a8c0b3479f87ea23223cdc63120dd1e0e08288be8efb0b7424643058a320c123bcc4eb0eed1ba61fb86e88ee70a8c3b9443b887603ca3bbc61b082a066a3a8c7510031196e28c865a8ee3047470381228b8f14642e34277a3da09da3b3cced03e11d861d084091cde1fa441684db0b4a06ea3abc51917e51d4626d86da8e9b10cc62f868e8bd7146c054413383761f843f29171227e21e445e887d02650a262f58289078f31d46ab412f83a239cc097408d811a47a40c3401b83f2003c743801b03c10f0616983b1078249b43a1825681630f1c49380b0815304ac054474b90e2385a1c5c77b071633fa188c241062116062c3858107c61936201864c8b6b16d4206474987e608da3a1c0132296129c0fe8b5b035223c4193808a8be307441fa85f0895711c4237850309f60f7c68442cb8956249201dc2cb007517461fa84ba824b174409243a98ba20ea239ecf570a423dd207dc0fb1f0d1ce623d8930828318140a04737825640ea39ac2a92029065629090ec823f065408f472d87f646d477b45df971a177c8d847278e4e1f3c27f931c8e4b14148994489a606121625c84a2879b0ce41464161a312))) (q (ReplayFast.packedGroup 6 0x3eda097c35d171e366a047cd6b0bf102361af8fba80c7037c7c8400d80c600340478133025e06bc3f38391011a1efc0ec408da56e140c28a808c87233e0c7788fc882670fdc0008639107614546d182e2825f07940d7812e811f00340478063005a1ec41c8882f035e1fcc20a8f990fd63f32047c00d0f6200b40318fbb105e111c09991c51fa6140c0474133835e1fcc2418499232a249c3df84ab02660d747e84133886e1e946a189551bae04cc7e744ab9f0225547c5449f8b9a169c24dc41b09f6167a24ccf050efa3c02241cf831f9217b47ea4447800220ec031844711d64712223c063001a20bc7ed8f870bda3f3220acf79171e3e021c8cf851f2a1fac7e540a7909636ca044c0a709a900361c8800d00c60004423841508fa223c39487fb0a2a18c426a84db01120fec78841478f6242fa006c391082a018c266913708fa18643fd85150c62135426d800d01122e3c7f24089835e1f9c2668795084e450c3d582a9175a03d412c828d028e0734044400d801a109c3d588f3088e14b48e284d909b6237c2c282a916ee047a223c35d20251056031802d0f6242fc23e92df0ff50eae129878c86b711f491843018e0216b43974297886632d2031c0631f7a1ec4180802d00c6436c35186e1218212ec30c8541099a1e5496688ab08fa4a7c87486a519e2090414b4345904e0e4a180c7b100c60eaa14bc0890cde127c2b6848284cb079c38e4063805a018c7dd87b104ca23348bc4265922245e426d86310032023e7e682651fb1018e0d78001084e1f9c42987c70f620e4430c847d097615cc0478063068a145c1ad83f3083210cc20a84db07a2111c24f83011dc20a5a223c01907ba4414303911a877b0f744704391805a0d7e77790de868b15cc3524321845e2442180c3010002214c04781af0fce44540f38bad205509960f38806847b18c43e842078032439a0cbc631175d02561548264805b00b404a8589047a0fa456f8455032e0d141904197812a08f41f4802d0b122b7c22a80df000a072c0ee86170a4a0e04269859917ae157c0cb86c1040e23d41de9034868b02542c4823d008a10c42398adf08aa0fa406f87c3005a23d47d39099206a126484e423d812a162411e8047086210ac8e692c9046a072c0168617068a037c27b88f52132427c81a876b1fe90c8647a9060847b08f4016905e847b08f401680950b1210dc3d28321075e08d484984d71eb63fcc26d8c4a86430254016832111ea4222190c02d012a23b484442358b12001c8fd843109561144269823507c5090e2ec8490847b0254016823d0b12253400384d71eb63e9484384db084e1eac190423d9202422204ac02d012a42320c1c3fb0305085e05683fb03d208261218436805b08f410b802d008a47ec22a820920cd08f604a802d20d5085e0168209012a085c835823d0b12419c81783af05b6302412c423d8b12037c26c84d720ce149c295861c842f0824016809520d641942c487cb263a419c28a84ab047a252a104c02d012a24048354203819e252c293852b08ad060e0f48446812b080c04a905e824308243aa40958242196404a41218406417c1018121012a085c25f85351fda41948368543055206f48b892010811048610b8095050e080c25f8f591fda060c653853520da41bc28d81e706be14e409090708307286c78e8391205e146c0c14391808e455a04ac0950406419c7f684eb0eb2419204ac20320ce3fb455b84eb205e079c2f880950bd1085e10182171f350c561c88d08842f3bbc8374203840612fc18a4203897e085c023802d084e4b340d7918b108e080c84781f121210fc62ca83f71595085e18a83f1093611547568adf08e615a422282168c13128c1f285c38e42486a1fcc159055a13b407a431587f200b418a90888b17460c3af43f9805a0fe484443f1805a0fc484341218866011c09091cc89bb0e4c20fd18f2386146436643f1805a13741f890890a6a423c35e909087e3107c1f8455187ee230220fc4dd005a05fc20f83cf229e101c0e58207008e3c841fa81e911821fcc44c8ef719d2151416a82a121220fd44998663211e306c37e854889bb126c26e802d0b16422226ec49b005a4234016831587ea05fc022867f062a40cc0788f208937126c0168fa48937107c0169089005a42441208481035e1d7c45483f31ff2128c847441f805a0fe61e78f5b000203cc1fa883b08860f5c84784db003218321f8c02d21190c868488ff3188639cc8bd431587ee0ae48c192e483bb01140ee842d0862161c19041dd808a121c1c183210c1100b618a81dd005a01141f891fb08aa22c449a43f186ba402a18ac02d008a0c541fc83f123f6038422a90bc87e300b40ee83f087f3077401683e907e30c5432c90ce862b01149668ba8855f037c1a142618c12474a0eec02d0cb207740168045126a00045d442178ebe21941f9821683bb00b432c802d055e0fe418a83f10a3603dc85e81e701523cb48a7849b08e62bcc0ee841f107a0b5411c917104c23faa24dcb0b229d123628d836f15f60bba1f8c02d008a40f48ab90bc862b01140bf84eb062a2adc8a78045091a0fc481d801102150fc645983f11e29123686488b31e710fe680382af005a01140bf914f200a22cc78642af805a0abc01688df07f2099c3d890bc87f3011498043f18f4217a2185c83b24cd) (q (ReplayFast.packedGroup 6 0x11ec48c9088900f10ac93187931f49200e29087e28fa31dac089874b0fa11fae1fb83ee8fa342243dfc3f507df0de489f83ef1b560412040c4d909ae020405a85b31311034e98e80d30f951ec61fb81488f43005417b87f7017a3ffc08e87958a4e05123c9c5150e9d1dae846876b022642243bc8ff28ed71e4c30a876a8f271e4c84a42bd857a0a723c9c11321121d6c7f9474f89020dba3a6c04722a91bb63098d01082d0f062b983048227044c84840b181621e6417b857f07811a3e29684d88b9f14a40d541138226076c845448385aa207a1edc0ad1dc61332168c019125a120c1ed8e312411044e84882d102261e2c267c4532322127c2fb84aa86271dbc22991b9259e058426784850d720f742e784d482270b443a7908d0226146422983128bbb011c1c1843086f7141428383190706161c21842d1a11e18a43c98ff305a211542ee9093034233848999097211a136c1bd905e8bbb11540228629055a177443e86ed211a47ec84b870d0d1e136c89946ed8dda05f2361c3390d85053e240814e85a31d3c3c9908f1fe61d3484986290ce60b4484686150b8e42523bec575232d0b467ad8ff30efa249c132905f02d605641689097046a0d0a168c6e106720b445919207046d1d367ad82ad0bba1eac43e87950e9a42323cac4ed22f6417a3a6c2ad1eb61d3484b8589046a417c96a84d68e9b0ab4386874d12851e4e3be90868f171d2c30d477d8e9e18543c59095211a1464848878b0c3618a484787630ef91e360d781788f17103c3b5861b0c2a05dc3a54783890237923b1c0070a6a1d8a3bec45321221c747908a1b07c23e941f983868edf114c670476b8e9e422a189c4a307ca0fcc26d831307dd1d3e3a7861a8ecf13ac42a4761a59a20ea3adc3f509d60c6a3acc4530b9a127c1f2474fa10600b43a5d0970c5e4242361c575043906c61c9918f0a361b0c0d8473388e61d7a254c51b09511cbe275810480e3115403891328e5b1d6c4c140a388e602ac051472987ea0412393c0470706115c216466587ea0522120c48104821cb22a2c1e907f64b34972811b113619942a2471d87f618e20a4c4370c72456c0a447158c663cea387c229029607fc909470589d60ce44a04493800e03141148e2b092601bc23492248e0318b486140eb803203ac0d142238ce6088a37ec62d21cd015e02b83d88d9b18c485646c1835e1f9c5df44f585be15bc8f484f48d4b35dc90946a18506484a33ac1ff038919c63c190c28cdf1ccc3874669a0120ab487046359db64072312c23524c5187630a8fc48c1b18bc7e3460785520f322fcc2a906722f3a2f8c7cb0e960d522f6d205108a13622f4c62d21a1178e59d8d5d0add170616e828a81d3071c07481c8820b04141eb45b792aa35746db45af8af2186a2cbc63321b115e6318863321f91506690839289870b9c17882b103520db447d445b853e116c15044b583da0ffc3b044ab89f6187224fc4fb0d4112363a7857888970a04334441588a64c0a202c5030ce105862298160856b0ad43c942078be6081a1cbc0df093d0d7625a872686a3112c1f2433b873a178a18bd2890e290bbe2db8350856347b41cb426b88a6195a132c4511081097e2d7816a801b06d40064247856a13cc07a41d385be074a103c5ad08224c720edc5c10d51023e21b877f1d2901e633a92f5080900a629691c50246136c5bb400d801a076c20a400d8052003403c8055011d076e1ae80288373081c8754029805200b40a3c12f217d00a6016814701c200a486d8153835e12aa06cd14f1e6102a61fa8265238620e406c4029805a00a442b409f84d6027a014c0290152076c261854081d7136c94b40298152003403c80290152076c00680790dc247f40f381af084e1c643f387f30d521f1c15881b91d1a0744653825f06fe15cc488824701d6200c19d815285b3184c63f8596815302a401681e720120c5c5d687e70fca1eb48c7914320d2025426d84ed022e0a9e00c90e081cf0aa45e740a981ce076c0169009237e00340548856854b146c3b38c750b7502a628d80a91e5e10dc177814f0cfe12343c5823908e60fcc7b1844f07c20564055896081cf00b407381db828e076c0068079005300a404741db828e00b42f4408f83ce1c640d782a5054e1f9c3f988990d5206e474681d104be0b6412381db011d17a61ae90088723136c1c840e581ca31fc48845e7818a2c6a0a3c1470f6204ba060c5190181051e01681468b83470c42885948b63045c30d45998c62434a2cac47b12e222bc1f6456d81be40ea2a1c47b0ae6179a261c51b0c7231d4261454182fe21dc869453982fe099a292ce2101ba413228bc5691719092e00c889d09b6092a255d29f072502d637f80b50e0d126608b8bae892b006487844838346170449544778a32146c82b400d805a003442b444788ee3efa20ac02d20110ef623e8777000212ec30c885307a212521c8cf3300323cda1adc71b009904be96f861a811b045c1d0400d801a023407080df06b606bc3f9812e86b73edc0d787f31dd63a32097c35d171e3f7a046c00d005a02341ad85b1035e1fcc1ad812f09760fcc23e92cd10a605fc2b989110832136c21983bc86bf15cc04dc47b01350d6e1ad8fbd0c8e0d7a1adceef21d212ec1f98eef08fa4b34429817f0ae60d6c20c843307c234fa1afcf9101ba) (ReplayFast.packedGroup 6 0x6f41268785041e3ffc909809d0df610c20d6c81b1ec5050e1c9918f0a32215c44886db0f3e438206cc71d1e690306009824d10da337463080cb1e2901d630a91ed04ee006438d83bb0aba1a6c47d84a7035a050a039c41f0fcd00fe96786fb04d500f603a90c100ea0364089861500be004c87490ed007e436c94f807321ce00f487582ab0742105c410856f0fd221f46cd82d51d021fe40f1820f02861a9201ed0e721b64a7c02f80130d0206e426d88c5007a433a039d0db08f607c430883b7238621448b888a5071e366c1548bad0ade06f40f182d50fbe15ea01fc03f21d60aac03990cf01821f4c6cd40c1855612f2039c763070a439c2b28eb30c2100fe0038073219e0fd40608019045e402c07187170552142c4c9916b0ab6157c79881e3007d030603990cf07ea439c58c81f10c2218f445b84b52386078c7b28f3102f647fc0ee8139208101ce0038763070a02ec873837b0aca158c1f2403d803221fc49685050a0e0b4422e81ab00e6038c0c8803c80eb03640bf8075217a085430a80c1219242fc96f85c6842b2dbc0bf90bd0c2a171c86440c182fe1d8c85e407581b2044c03a817f0182434c866847b0c62185486b8b8320cd030602f80c110ae185410a821b2526402210dc01300be030442b86150552086c31885730609086e31b86e121c614641728cbb10b61e948b8886904350b96870818710fe0b447974215876e0e4c426918f052e438c80484a125ce0cc40d190e08183185408b83b707260de4426887b231e21e4060829721ba437c87190090a321b6c17284db21c20f8c32083e4818341a4837888520e501d606c805f0c2a044c0bf80c121ae0854833817f000e401c154822f1eee216c3d2917122f603d40de8f6102ae083c03a421582fe001c5b284dc8183017c30a81130a6a030458083850a9e0aa40f9862921f63da42368519037a1f9c3c8918f095245420f9d0f5033a14640f940c18c2a153c00383932386085480980c118ea1b6a10ac3a110260e4c8c787ad0c2a025426d821507ca16041ea84510bb9153e0b880070726470c8c790731eee31d406042978f3a15cc14b44a187421284409828d0552408c3a8902080fb006438d807d0631018628d83930b76470c03040c181820c8e8c283ea83bf0b541918bff225d036630a85a32182168c65e90e921b618c423d81df219e1ce41c98f6523862c8406c41df8b4643b465e90db21d211ec31881df02261d5c87582ab074210242a787e910d210cc0de820f1aee195a3abc81b21b643a402f801305a2216479841df8b4632f408b881b21d2439c86d8f6508f6077a2d1c5a3025e168c65e90be8b4732f42d1861510ae15cc04d8305860a43ea2d1c6150dda044c65e805f21c61d5c02f801310361dac79782d121c21b2c155879f0b463dda3cfc4ed20111dae28c871c8eaf43343ab864921c11d5e00c84db0d691bb665e85b08b1743ec79a875721a5150e39385398b0e1772273c26b09ce4622258cb1921d112a626484330ad247321e0c3f70b160ae2152cf330c523cd210ac215078243d480682a51e650f063148ebf1e6a43ec152c2a90a32061a10ac3a10fd20e4c10a90131de23ce210ac047083d05c6837862920d9017e02f80e7a496186a02fc54300be039c0b8817f10ae085432390cc842b0a1c29c40e782e2044c2a1817f217a180c073900682e3017c0b88615078105c60b8805f20d219b43cf906e80c3136c030417180be237c42b405f8a86017c0b8821502fe434c143862f110205fc2548266842b05fc86c41718a8614d410a805f01ba0a94822817120dd0a9630a8287126a0a9406e84b111d90a9665382a520d908562a1805f01ba23ca02fc1130a8605fc02f90d3217a4364317860320ce12842ba86ed21a9017e02f83850a85017e089854302fe017c10a90d3217a419c3b588d38c2a435a10ac5430226017c29a893511ea431486190651ebe08541528575076e184c8fe878f11a523d62a1811300be23d47ac8f690ed618547b648f58226150c02f8535126a185447a49358c5e07ea47ac8f520de12c487d48f591ea41b43b590f491eb08541d087e9037a0aa47f6876b2025017e0bf90d921fa3dbc8658535078a43dc80a821500bd23ce0bf90d921fa412c29a83c5054a43da476d0fb209243d431782a491d7446485f48e18c5e432a336c5792241028633680a080bf0aa402f45438c2a150a46fd0e506be43f22a1ccbd0a86485c30d4543997a215c1e0c3c121c6439489084b0878315e41e0854321f5234e26d8d2322a1230628c90d6916718bc88148aba026181c88148a98aca439a0fdd1c121e10406080822d03f60102425c62f20e91a7e163869e908b0c1c32a413b85da04ec992420da62a4c720d6c325041a06b41698283125516f627685bc9083003c085468f81be1a3a41ec42b070a08d2413c4531259207e3858164900f140c6708c6d19f91fbe29081088ddf037c3a6466f8fde186206dc3390cdd030e002850319c20ebc13283e306a2030c2c1864d01b517862ab86aa8bb3037c28186ef256e09941a885830a4e06aa05fc5f50bb2178405f46e5a59e1b948dc479f88f6021a3c5c2df1771021e2b8808718fe184a3b5c57506724b5a089c7d10f161dac089909111ea1e7c845411382264222337c5210cdd1f4684881130ed61f44403908b0c62))))) (q (q (q (ReplayFast.packedGroup 6 0xf408990e121ca438c86f90cd076e218c46284db09ae13542b4881f230101a602f8057022601a4155866d0742204c87283cd20d102be1158f2e80d300f402f80570996438202bc03d008e044c0348589107a10ac2a484310bbe015c04690bd20ca40144468f5e80af1624218847323f610cc06f84bf011a030c02b901320e622347b64057855602bc6cd84f300ad030e81e8bd121ad023645890d480d300f403480c3007a03640344075a4224112034c075022600f403481fb011a004c20487a5217a41940858f5f200a05641234069807a01d40898069011a04b488181d305560e8440983cd20e504b6155812d0322450c0b2841683230aac65c83cd205d04b615581ac80d3044c03a82ab007a02340238013078615f42c187270d12149c09184d505aa136c09688150c5e434c8078069069904b615590d9202a1eec60a4075807a01d40c880c3825a432406f81fb0185064601e807501b304b4089804701b207cc3b690d681b3037c25f80d9032218bc89690d3201e0fd440541918e6a06b206cc0df097e0e8406c88130322050c833412d808e0c4c229812d07ca13fc4684075807a01d4863808d008e0f0c2be85830e4e13f426a852703f6030c86441fb91c24312061d03b09a242f203ac113007a01d487f808d008e0f0c2be85830e4e13f426a8515018607ce88181d38c5e43ea061c62121ad01d60618075024b440431790f88187023402383c30ad215f42c187270c0a13f426a851523020494293870b0d3a0a8c06181ad02cb18bc822816521a506b686c904b02cb0fd448b40c3876e13d4431904b02ca4112046c047229a0c4a02fc05f03a6023408980c322121af488540c3807a037c06190dc811b017c0e98113011a1fa486e900918e606b20e9c681007a011c0598589085647ec21892c901be07ca059c09d0c35017e02f90e1007a011c05980df03a616248fd8431259207ce24382cb0bfa0c520e9c113218e027403a40b38226431c01e842b013a00f42158075a0220e8440982a9051a440419c907080bf017c03a80b3217e00f402f80750226037c0e99123203a416c15481171041074e08980c3a1c635a48048835207d02ce05980c300be01d485f40c380be01d408b83a10fd24374804881b055241647b140b380be422c03ac03d0b1210ac02391fb08624b2406f8487059613f426980b50aae1c7c34e82c907621d1c6cc405f807a044c02f80b3079601d41e584bf06f244fc0e9910f08fe149203ac07509b6231203ac4d709aa01d42d69180816700f404e80c303a6037c05941d3813a0e844098143115641ca0a1c0df097e03640a181918c0e0ce46c88d9a8287134481740d9a02a20d482540c3808e0f0c2be807509b613f41c189dd085901d603a84d481674324268903a813b0f140fd405f807a017c8668503013a134c1f285ab0b1e17d435d409d8a06101403ac5e10d75017e01e84bf008e017c301906721a242f486c90d321ae074c0598d710ad20f0a02fc0470a0619642ec82650d56030c35d86d511b500fe0638a06807b027401f803d050e017c874807519be1854876852101b214d40ed90da81b3433c117815a80eb00fc874805f007a1854876807521b611ec42c86a91e62470c06c802f208101d601f805f007a027403a90eb0026044c0a1906b02163d941178b27201503668f688dd0f320cf406c414380be011c3b1850908a64b3c02c84e70e461bec150829f05ce0b4a04ec03f007a044c37690e921ce027486d800108f6076c429883b0ebe433c4b883d1117d02761438cdf21ce0374003805f0c2a4ca48768521013a433c37587ff0c963cc421982611ec9027600383850176159433c809c8183344c14d409d8462027462c8aeb0ce641f481281591ee50276606836504be1c1a039c507121500fe01f803d01ba044c02f828700e618540a188570322146c04e80c121c6402428e886f21c10646822903f209211ec9718b82828705fc3b1822f08ee1312039c03d007e0374143807310ae045c04ec17f013a0e4c8c7885100c20a5c81f407381ba0a1c30a817f000e01cc1338b65036101ce00381f300e6146c11f4073a09241143148072813b434c13387cd219901ce28c85bb06f20e4c26d913f231e0f8c26483f3064500fe01e86150226017c3768075007e43ec87f80732092146c43b90e3008e1b942c890d680e718548f688dd0f320cf415180d9168e3ce201fc05f007a1bb403a8615022601cc29b803f0139032e2cc90cc813b146403a8857013a030486f90e10d960dbc0d7866711861ab2060c64725c5027628c861523da0e4c20b91c3231e21f444890e10eea318422d82d51e5e0cf43a1829c807f011c20f86150a32011c04e87e71186050c15181bd041e030412684c3054200fc3c2921306521be42fd850f1a9e352c3538cc881830a8c0dd81e3037a083c0238519002618548f688f119ba0b5426182910196013c35887310caa210c22980c10b16199c57941438026146402391ed053e0a7415882d5049a337413e804f007e19542198b090ffe435204ec393036220e48c7904709922f6c2b492cf207901ce28c805f007a1bb403a91ed022623743cc833d054601cc0a1809d01b30bdc0098615094e07f40d481e1064e3ffc0918191012622ea04ec09d0c62036204ec1871e5d01ce0238073008e1e6415188dd10da) (ReplayFast.packedGroup 6 0x2bc00c84db0c2a1ad47e240af87ea3f0c19b861c812b01ec7de807b015e07ac0bf8841012a3efc34a8f4c83d700747dc807b83da01ec000884703d506460c8863883db01ec00e90bc80f701ec00e81ed0fc207b400088471306437a0f6c1af01960e4a03dc1ed00f6000441d83f5175218e41eb80071b5507b603d81ed0e5a403a0f6c0011076211c1fa898307ae13ac874407b80f600740f68247200e3d842a490670b12097a123c4270f56434c803874f0552145412387c921b1091e2c484d325aa419a0f6c001108e433c869878311a501ee03d803283d7260c862407b893200740f5807b0002211c4c190f080f700740f581af03e2000403d8045175107ae86881af03e2434a0e7c6fd21b506ee2f490cc813712043148918803b026c00e8fb682ab13fc2c486250bb612aa0a9c001078d05461a290be81f71c0485f409b813600740a3409b803a02bc04d8759006503ae000875f10ca175a06cd2df217d026e00e809b081e11f442b83450c621854889884f222d026e00e809b217e06f4860409b803a00ce5b7861a803b007401988730c35007601980af003a026c2e680eb1f75026e0198150812b2c7c7e04033813600740578095006618c42bc80fb0c2a43ec1cb80d881f7140c1f183f30975026e057801d012a1734075825b088a0e8489086150b72026a075c4cf0ede128c4a3845309ce473c2d9872b082a0eec18b409b90ae186c0d788110fce18dc36b809b224e3b2c76382ab0fba31e40f583cd03760cd4199830d077d026e42b861b086e1e940d788110fce1204317838707e60f8c16784db09f6026c15581bb0c3e32b204dd1292042179412981cf1955025600e8095022e00ca04ac61b013a1964312879300f5007604a8fbd003a02540a9840f10ae15cc04d82d91bc218cc2f786151fb61464264885d10be44fc45e884d02aa11e423a81ed1fb203ec07541ed85561b2c47c84e509be31920aac3eb115e10620a9c8cd0c35025600e81ed02a5007604a80af003a05547dd4095803a091c3738d8b07e60e1c88f84370f4a000443281af1022119c1f284db0dce215c6c583f3070e025480f4247815e0074123815521b5091e2d8845507c20f941f984db0002219426385690e660e8a0dec0011251039e0b8861a803b02bc00e81bd21b6039c061c5cd018506f600088650b9a186c1e381bd2242128c4a3845307e624848e741bd8b9a185487180c38946251c22984e70186170c8e7401d835e091c3f388a9003a06f2123c0010c2a01ec1e386bd21e908fe23e866e845714843a741ed84fe133489f84e10c2a43ea0edcf6f0c5e3da20c3c515030d074e42c8efe836318e42398515019d064600384c0815f02bc0c88fb6832f0df47664191815e3cac0e990c4815f02bc77f8f7f03da0a120a8c8e71f8102be0a88857015e06c422288530456076c0cb8191048e3cea0cbc445032e076e41d884703b6260c79a83f705c6225426d849484571114429822b032e064486c823f21f908ae2228853045611f413090d30b7220ac2774261897e1114429823f0e9e241c4178f2d200e14542b48d7105521f6c269422ba19a08fc86f41db9e5e07f486f4197a1ca17e480440af82a2111441d80af03b608ac0cb827684573cbc59c900883b7438479b893b21f102be0d787e704c202bc1158f2c815f06bc05781db04ef06bc3f3822b1e6902be3f380ae84c343844148f36842b19b430d4151842a06c4130815120ce09dc78e415182ca1dbc7f6853302a1098610a826084ef0fdc1c3906e84c341c478e81af0fce08aa10dc00307810856222883b0362085410d82e30572136c2199191048f111442381fd21fa17e4807421b843606bc3f382471de2401a12fc5f921b1091e0b2876f047e01ee8078f69055201ec343423f8e920e1a10dc1af0fce08ac0e990f8842b3cd410a8f2d088a211c4c142158436085479b4231800600141a1421b82ca1dbc7868ef9125e3cca10ac1af10221f7479a86590cc21d3c28a862483fb120459041b183fa06c2033c067021507f60e98b470552403a0e9c48100c906c679a848106de3cc428c86151e7106b631481b0832311f48f5412f8f8e450c097416b82220dca0b2c503226505560338840825f462c19c85751bd20a3c2418154825b0c3c86c41218c563292061c5cd0e36139a034c2ad118d019e0038ead08aa0484217405f8c2a015e02f812f00ad017e02b805f00ce044c061803d00d216e406f81db21f60366213861b22864b8c65c90f88187186c3f0859880d3103c2d8406780ce01a4862406780be015c01e87d10186019c30d8cf721f60364402859881b7136c47140d989960e5c8228c090fa5030e3e8803d00be015c034861b19ee3cd40f681330e32166415585b921f101a602b8067905e00f202fc5af00af017c02b90bf018600f402f806900ae019c06f90e301b24384804903f0a42172a033c03d00be015c03480c310ae438c06c90e105561b2c4338f2f229e3d8c06d90cd20120d340338fd681b73d8c42b85a70dae0b3c804816b02b22c1a06cc5b900321c6c80490cd09b60aa41fa88e91326183c16a8f2f041e129c909406980be015c85f805f00ae00f4034885701be439487190df01b640fa061c05f00ae422a034c05f00ae42fc034805f00ae044c33680c30812433415a90088187017c02b866d00d2)) (q (ReplayFast.packedGroup 6 0x204c06f88ad1ea504ce099848b0c3504ce09781b9026504be097817f0456436c21d8f64845704bc0bf8f310373001c1e04173a5ca0f4c2398172825f04bc1158f6520163cc41fb88550432136c2798443037108ae097822b1e1a0a3e1fa876684570fdc3b38f51079e000410c883b088623bc1eb421b8ad205ce2198428825f04bc7b2900b21de430479883f720d605640d7833906ce1fd431c88110ed20874147817308e6145482085690aee0b5486d8127000610c2097c12f200a35cc795412fa2f204bc0b7800105721fd4432841304564022097cc4506c63c347f690151fbe109c10d812e86c71d9c1fb8f3b06c63be2115c4eb255608ac834857120e90d8e3828f1c83830eec1b181c086cb43341acc23f1f710cf60e2895f0faa00e219bd03f047e3e4219ac59721990cce29691c506ee1b1a194d04b0eca40ba191d2cd015d0b9e2e7801e84f709ec1198c3908021acc27c409185ce138c0858e2501220e7a0c5d03f0316438a18bd0bf0fda40fa18ad0cd08f6434a189c3130fd63cd44178f2e8627433441790d2861f0c14823430d8c520b963088673105a227c17243058ec22f6a180c30703890b9e712839f112e1522172c6430c461c2c8a442d982fe41020d6d0d3219e43440d6903c85af3ee47b082171e590b4e7dc90d108e2434a168c3010e1101b60e5825100d90b3e7b1862d1ecd0b2e23382290296241432a813f04150b262fa85388193010c22f80c883a7074c7e042898506082a13ecf4308e23d0213bc5f30b0e1cfc68442418482085c7b44263a1b60a24871425b896206641448b6e848f148481f423782064a241dd872a82a305447db422b9daa1d94872420781ca41d20f5d0f721ce43744918fbe839b11c486f41778fe6204445641758016179a0b1d1db0c69056e0058b9e825b17fc103410780162f5a052c43f0091017e02f804880af015c024401d836a007201ec03d009100a606f802881074b344328e448047145416a84370efe10d48e880ad020e0f9c0128023039a04a40528082820f0b5421b877f015a0f6c48181cd02e60b5c01040bd8ede140c1d7835104ca09243558561046d02d622280ae8163148464140498226007630a801d009202d4058810701c23e4417b8d1d0afe07b48eb827c8163007402480b5020e02c43fb812d0b1202f47c841078092041c05a801d025b03847dd882f1f81041e05a8247016202d407b801d009203842c4926312a210a428a84330ffe3ee2058c107016a01240588f90820f02d400e8049020e056c0b188750259058e00e8049020e056c05a8fba82b705dc1314107816a041c466812d8726470c7e2838f1f81041e05a8fbb016a012400e8177104a186a05ac615016902f616480bc816b007402481070fee02d4332812d01c241140b190d2825b04b405e851504ed04b6070882f207d02d600e80490fee041c0968515017a4114083801d00921fdc0968515017a02d43e4904a825b00740248107016a19940838049025a434c0589044825b0d5c8e1812d0092098c04e8392816b03842c4880924c605dc26d80b50a2a07ac0ad903c820f18540248175020e007407090fb105e438a0bac10702ea1cb487d4175803a01240ba85150f9615a4083907321ae01c47b68511202505d6083874f21f5041e0248521020e103c23e888f10861ed40ba85210af2205a0bac25b0a4203dc00e80e123da17b442b875302ea2ee45e58bc305aa1a9c3bd917d1791041e08380490cca0072084c001015d041e08381090a4209da084c521003a0124084852104560b2c40190d285971d3c88e422b8a42098c11587e321e108ae115912a84c71dbc090c45307ca4c0c242849e821305dc0ca4107820e1fbc86f41078c6e03dc024801d05960074024810700e22e845d741078a42041c3c681092101041e29081070242186a083c263034e041a165c0e10b1220241f4926302ee034c4a885530be617dc2a342c9a63a02d40f5c5b30f321a5c4c440b1803a038405887a082c702c417b80bd1ffe1e54992404982c63ef40b180490e5a43a20b1c615009207ac7e2851902c63dfa15ac3f50cfd07ae39690fb0a32244a024c049219e01247dc861503d50ac60a1861a83d7012446081958e9e434a0a1d0d30c5e4362024c1eb02863ef430a82b5055200740ca90410a9a01242e482b0856b0aa425183f305630e1c87442ab8aee0d620a1c1eb02860a7e79890e910b2436a0a1c1eb1f7a07ac0a1829f090243a214fd24b0c763cc20cad0e9045643b20a1c61505521d8c08181431f7a41040ca829e855312c430d429f8e9e18e41fd8f4684fb166c43641eb8c2a07ac0a9827c83d718540f54297909641ba142c153033109f687d827f21c509de30c82618e9e437a12fd2e3207d07ae0a981bd0c36066687a862921f5050e00e82f70dce114c8f688dd053a050c37d93130852053472c865482df1c547974143802a019c00e84530a76121491484290946066490a83a90179040e8c4848509cd02be41d88470205007600e8112812b3d8c3188f6880f72e84868401d80f63edc30a81eb003a01ec04a81ed0742204c0578f9b03da105c0b78fc11f8e3f1419c88c51b721bd2057c1ed02863f1200ec07b015e007403d809512023ee204ac07b012a091e30d81ed8c1a3f0204ac07b012a02be43a861a812b07ac03d80951f7a) (q (ReplayFast.packedGroup 6 0x4b4962420d97de0832120c0d3058217c2069d31d10e2034a01fc043007d0326232858504a619343e740b987160aec15f8043017200fe0d48225007d02e61c582bf01c2106c27d93150192197430b82f50a5202e2115c2f5017214a40efc5b508be10320b9c1a9044a19d2097c04322ad02d686786af21cd01f619181ba804f008c013807d22f202d402d8759013902d68bc802300fa009c05a80c30422009c8bc802300fa02d40618171086a1e3c21387ab035e2044418825b15ca2c04097827702aa136c8bd82ad21e618a487c412f82e6136c097917a82e70f941f1858103be0554219852f0e7e454437f86c7041e1a4c0e440b5816a02720aac3e507c6100c30040b588a6128c1f283f3016a136c075906a826715d43e040b5884e1f1c966886508a6128c1f283f309b64b9423984290ad2131c8058f65142e43ba03ec02722f201f40998589106206bc3f988111ab6055406f868f016a435a0aac901207904ce41880750266050a03ec023259a06bc21388650fe620443d58d5b00fa05548038f6120ce433c86b8b65045e131c8bd856905460ab40e4863f21aa0c1c3a08b8c82ab4b3441d9267045e2c0414784b080fb4b34432822b00fa492c0aa87650c5e13ac8074155851e405203ed06b051e3fb2013c023106205548bc802702e6045a013c117084e1eac2e6866d00fa40247b1906904c6436c01381910cd22f7203ed2cd10ca085c837929f1daa136c00c819109da403a013c07d00320cc418c8027043905564188155207a201481f4155a2f2055406580df064508d6871863121f505568bc8155066a06ec86690cf0642419a0aac15522f1076e0a1817f249505e616c903c82e719b41cb825e82ab4b340aa9009051e436a0aac83b108e45b2097c2a3039209ec0e340278e7e145a011c0231e56008c09781731e5a05e401381551e5e085c79a41799e6a085c79781790d7a3cca0bcc82701d905ce011812f1e5a05cc7868f3b106206bc78a881101be132c79b82ad079a3c720b9c0231df23cc47868f3b0d863c7202dc23509960552013c5b90571008e02d81790046009c0b9815501da00ca0b9c027004642fc10b90c4804f076c011c05b02f204bc0b9802302aa03b40138155899e08d40aa880881db114c4a384a307ca091428640e7a1e6060c87c4027906210dc3d280270c361af475f84b10422039c1fc90f8804703b441881af0fe6204466a82411ec640fc7dd802304c1090613f8240842f11ec10b87bc848341147e082411ed103b6097805b02f205cc000884710a6064407690090b2a403a076c1af0fe616dc40884370f4a20c41568c1505aa03b48348f63207e438c8bd802909da436a076c1af1022305416a82ad0fe616dc21b87a50002219441880ed04fe0962014c011005103b682490731eda09bc8bd90ed09b603b212cd04520de0044137802921d106460008853108e43842ca90f882e7064480390d51ec20ab48338159084e265c4aa87ab207a435c07a81730bf506460c881af1022433480390d51ec23ee41568c150c32265c011903c8483008c30c4191a19a401c86a82ad086e265c12c89550f4a40f416a90d7002200a42fd90cf1222419a0bcc05b025e05e485e90cb048206443c690c2848323ac30d417980b6000421b81af108e1e944088215048220c40bc9101209640547b790fd182a0ab415883571f8d0ac637790ef17ba41d20bcc831035e20440008847056205e41b3836f1ea23f7c80783631efd0dbe0d78811182a0ab41e6836f09460fcc7cd906f09024b921b7c001108e43c47df8f6706ae410a1b3c047054e403415683cd20d90ac60008847208e43e48088f6b05623f0c1b1cc4306af008c1ab42b1a08e1d346c186c320e1090609782b0842f10cc39d419188a6251c25183e50912102a02dc05b0066016c41885b1004e09040d787f3106207a40f8806507f63bdc10490451f8211cc11c80ab089e1d32013c1af0fe610dc3bf8f67208601940f4871d07f6085c6748ef708e60824013851503223efa16bd06f21d2039486f42b98a06132c67083e3046a12cc23785fd0815081e10390ee84573d8486c90070456433a0dcc18321a501ee03d861a80b706e415c805b0e3624b408190c508661ef485f405b8572016c3b7850319c20f8c231845d0363102c2fa85550b1e1a2a02dc2b90372432c86090c500b606c485f419184720b540c842b98372076e09790bc837304bc0dc81db0e360ae40328f69020611ec7b142b98b72006426d81cb00022194496861708ba0c6403e873f06622e342b484c72016087483541dba00e10dc0d7877f0fe60b5c0f480650e3a0fec6748ef71d2a00942398515004e0b5411c8191207906e60dc81db0c350646055812903210a9e2298270837304bc1538001074206e433642a7a00e436416b822b219e07a438e91e30a2a40f46b884d509b21c443778e1684571b0c83341b98ede06c622984a3128e0f9420585070bee12b42c64191889e1fc20b9c5890d1d04be0c8812f1df104ce06f8108825f0644097813302e610ec79741739e1a1624000883b07ea31040b9923d07210646099812f03223d7c0d88f6303720ae420987f4832304cc097861b03220fdc00087f5057220ec209844307ae402486e84db09e60a9a0c8c3f703220f020d8c3f703621fd2099c133042906e61d087eb237a) (ReplayFast.packedGroup 6 0x434c3578f688113007c03085fb00ba16c401a827721ce433c87483f5016a0c4433b8f651f7a11cc08d820c80c301742d8801f050e02248058b01201e403423880611efe47f450d4089806a16c402e865904ee055426d80b702ce186c0b8862904220674044888682cf41bc7b48001110e211c43282a30476059c82240b7803e0aa202ec0b7003e017208dc04501ba059c0ca8d63057606a4073c225140e0a040e2405d8bf6017430d82a516ca0c14073405da1ce3cc486790e903d20ffc02e82e2816f16c400f8659016e403c2a28f0c816f02dc30d8545054902de874906f1ed243e479a81e907f6109c000815909da020c032871d0236082401b87ab113603d407785bf0ad60dfc05b849d0c4e0acc246420d9586286a0efcab90541075e19f82f50541074616181b70696033493d81c918720c0c89a869b23ce1b4435b85a90a15070686a9007069e419a0dbc33f05ea0a6a0cac33f05e6224a0c5c11722f106062b987fc81733734093403583020b0c10a801f0172014493d81c9000e078c1078035127a06140d784350fe61e3c3e281d105aa479c198818b02fe402c8358f65043a164c8a8418b9ec2433c80390d90efa419a01ac18124f6078c16181c904da1b2401a83f50c4e000444d403583020b0c0e4820f24f6078c00f818b006a434418690d2806b02e40c0927b03fe078c02880dd0586072410a8035046630e42009193226a0b5426d81d10fe6470c8c7823b0651062e0e4820f03c6439c2a582e521d106163b18050817306040e580b88303085400f80b3024217ec8bc8143259a0c2a0a4ca1b02fe146c133412f894a435a096c1150f46184a090c45302060f9497f818081a70f8490d83e4806b44cc3aa81b7006a147a068c043018a281a066c2bb0c7d02e616180e907620e940e091e6816303947f64089854606ca029c1c90802071a018d0e121ca034486e401f8062014c044805b003e1ea2044c01f00a60e2c15180e10836136c0eb80b10242022483840b1803e41a45d29178811341d4068906c803f014c0eb801f0162404200fc0530112072c00f861707160aec15f80e1083613ec27f92a703520c1c09f865508ba0b9a00fc03100a6022402d838b05760a8c070841b09f6136c05c81631ea24024806900f08f610f4134883f0b3a088c80983fb0a2a3dfc17d8f0d003e243c06640b981c2106c26d838b0546221c018805b059e186a044c08903ae404404480530163038420d81d707160a8c26d80310171022602981d701120484058805301c2106c26d838b0546034480680e10836136c1c582a301a200c440740d18e1a18ac2d040b9910e3daa058c38b0546038420d84db016200c47b7408980a60e2c15180e10836136c01880891ede02c64439014811302244359008811300c4029838b0546038420d84db110e12dc30d407b913224ca029c0530cca419a029c665011200c403d80e11ec2401c866842714361eac7dc80530a2a0652044c66500623d848038427259a1eac42380530a2a326c869407d83520c1c33a407b80f6419c3d88f1c80ef109c03b863880f700c43328f61200e3cb4213871d00ef1eac28a805280e31d3c7dc405382b20d543e584db0ad203d43b9821c806300c41c582bb057e038420d84fb03ae014c8a7893f02e61fdc1ae807700e2032419f870680ef038417988fd0a56077a038c03100e2014c49f838b057e0aec0b980e1229e106c11583cb00f601dc19b8379227e0b842908b3b0fae187c0bd4077a1c6440c87a82ab1f89014e018838b057e083415d80e1083613ec038846503960b2c029824104b2167c0d4822508be034403b407b9f3608fc834405380a60384018838b0546106c26d807103ae01ec03e9013030a3f7a03ec25d099a0884824407b9e6e3ce448d826880a700c403d92bd0396014a03dc38b05760afc070841b09f6119495381a9044a0714225845f07561b7a029c38b0546038420d84db00e20f2c05c808900a6097419b40539e5e0d1477f40318062024407083e90cca01ea018c05303ae01f417d80b1029638ac1148201057e05cc1068259006102c602980e1229e199486681bb06b101f602981cb00fa185c71582bf029608040ff81a903ae4a9c2f8812d0e1d01f60708053229e075c12280d30ad202c4070814900fa04ba0a4c18b21c104be07087fb025e0f9c0a440b1a1ae43340dd903d01623ee2122c053048a09061e5861a825f18642234089a01208fc7bf405381c2014c6b181d70482052c114842504a204bc12c87f703520a0c1408655140e11a423080032646094c293808884a309040a5842503c6014c114825101c2358c0eb80d3099a44dc0e882d505420cfc09a81a90506194a12cc0e105e60cfc15042418cca06ec30d405384a2075c2f882410a56149c12c814b1c5608a41a48425057e051410688a700ee2064029425984a2075c120812f01c20f2c3df83cb06c9094607081cb216e0bec12c8d63254e08940d4803f04be347416a825b0296078c14182510d8a074432a83550fe610cc4674251a19a0944833903d0d0a3ee212fc0e104b2358c85b92a7035208940eb825b02960a0c14083730ca611a409a932284b7038408b831284b30384336831283830d1c1dc8347057e0702018c0e1229e1fdc2f882410a56149c1798031069201da122d0b701c2358c9538172825b)))) (q (q (ReplayFast.packedGroup 6 0x1760088053004a072c06083cb01c900960e580c10796028a008c02300a60044012805d10d643bc3bc90d880bb072c06083cb040e0174043847b05ad017687483b708f621348f5906a806b38ac11482c701a100960628043011a01e402e803b19c2140c177869f1d46281a008c11b00a600440128035100a04d201ac1cb018207ac1fd818309763f02012cf3b1dfe248c7984011900a014c01a80fd0086051c07d8011099a44dc012414780a6072c060818a823700d4029802301de046c41b813501fa0fdc25d89a922f104d679688291f71046e07d80fd10d6212482540fd82de45e207dcf2d207a3a543c3817681df3384281846508be06c41f140d384fa3c0203cc83702e900d600f8034807720dc062800b00ba11ac03c803a81470004051407d860e46a403e40c98da609b2055c01f004d028e4298847100e008a012c4cd0f020fec0f480651dee028c012408d840234ba037d11303063cfa014c1352425008e014801f00464014013804501222c0432c876d200d008e014801f0046009c048806f0cb202342fd80ab21e6435487590f90c5204b2055c0c9015612c44fe817f0ece2b9407883f7054903261568b6501de433a046c029003e008c013809100de196402284bf068647ec06f8433011a0264279811507b22b9441c817681332d943f68d7080df00a400f8023004e024404e91788047007c8628023003e00a404890c3218e07c441c834d0cb242f2011c01f218e00a401180a700de026486040a7803e07ec30d40998132030c0194099860a42f2037c05b120242f2018c01f217900a602980291c56007c0a58325059a0db46c982290cae194c230867c805300a487090090062433408b80aa805300c401485fb00de401c3bb900a80df00c401485fb003e014c04c8e2b029608a419282cd06da195c219806f0de61ddc875406f80de00c42cc406f80a600c4014801f013238ac0a58325059a0db42fd806f04524bdc08a406f806200a40374099806200a42fd861b039e1ddc0dd406f8382433a014c06f0062014c25f8029200e02640a58abb03c63f7c6cd87a71efe08f4807409982c640341db84390dd2213478680991efe453c3f68d9a805300c4029801f005238ac0a58229064a0b341b6861b0c62195c219859921f213cc8514029805200c430d81bb0ba22352014c053003e072c0148e2b029608a46c98325059a0dac0538d3c8053045c03784bf00a61fb401490471b061e9a014c03100de0ab480182d505ba0e843d78029015713cc3944029a1ae00a481e406f803e431c8028031217a13cc03788011f6d01be00f90c7200a00c485e805300860324715814b0452078c19282cd06d6029c0378f2b01562ce41fb92848193007c8639005006242f427980fb0ce100c60e580530182007c06490bf0cd2402406990db022e00c2060c0c101f900c687084ed006203be441817d082e0cc42b4887d0c15034e02980d301de03f408b40ef81a6014c0e580c1022d034e02980c901a63eec07e81cd21b9034e00f8837062d032602980d301fa03bc064811701cb0d147de80e51f3503be0b183451efd032606980ef00a603f40a3811b022e1fb41a285e31f220b5416e80851f8a0324347411b81a6014c07e81170235051e06980ef00a603f41e58417068a450c7e38fc3055a0f347cd411b81a60d140e940ef80a603f400f80ee81fb052c114846702d6362a077c0fb02a1034e0e580530182062a066c7ed1e290306114881d0595029e0218b9880bb124c8a74053803e009c0a34035a17e44648bc401f803e00d4029805d01070b0c04181850d9e001c028408385861c6c34d81a3067e071c196819280bb014c0608091006a030402e8053003e0a1c04180cd021a029c2fd80d3207a435483390071ec2434c21381590f56462c0778cbb029203f46218fb8814f00d40298083021a033402e801f0bf63d94835900b2082221c15181c9038e0c1c0f181b7014e43b2041c05d006a030408d801f0bf6020c0bf8053033610cc486856900c222d42148307108a05340e2411b8106007c798900b21d64b3441d8b38810701740298035003e0a1c08d85fb1e5a435483390071ec2020c2138159110e15a43d580ef054604ac133903d116a0a7405b82d5060e3adc01b411b80ba007c86740d382fe358c03e80d3116902de06e80b6821b033406e81951ac601f2069c5691219030602e801f0bf6186c000830b019502de15d82e880bb00d4029801f00ba114c3b180d300c2485439088b5060e09aa02ec1cb00ba185a030c2bb074a0a7202ec03500a6007c143805d053e018406e80b72012403c1af8fec816f13340c88001227e13b4432823b098e329c2b9903e80c300d402981d703660aec1838d63035204fc329870b0546007c02e829f00c2402410b900e80c306bc0c888b906e9017606685cd00ba018415f810d05260a5403e87410e121b1c90a82f880c307240db830680bb03346b181d700f9014e0e5801f006a16c402e805300c2185a05acf3921ea23fc7b640898426435a030c2c303a203a416192a105d61b4c0f7869b2346154c37c86c680a70b0c0d081c9038e014c61c827b0181017649885b1003e017403080892016403c803900d02fe11c450d8f7e8113007c03085b1006a022405a811b008a06b415a830e816b17ec00080b511b20a3c86840b5a1e2) (q (ReplayFast.packedGroup 6 0x40148078165006601cc803809b1efd00ce019805c804f002c0118011004a02440e58027006a196402e803b00aa31140bf84eb01e22b94096403b9f7a433c87390e90e26245201ac0270076002c0128091013a00fc01a805300aa0de489f83f5130604142758fbc806b008c00580250122027487e90e9082e00d4837403f8016008c0128091013a009c01d8165007e1fb402a8379227e0fd44c1806307dd0156005802501220b4a01fc00b004a008c0b284bf01220274869806f0f7d009e01d800b0046009400886a3008a007c8a780c5007e07743688107004e01b201fc0230016009402a8031229e024404e80730fda105c03c817f21ce3a4c01f4079a0ce35c401a90d880e7002c012809100460274018914f011a12fc41b807903c601bc04c83790fda21e4499904280df002c0128091013a1fb4896406d8d3a0b1c0718a07027206fc0ad403f87ea188448c868d020a171429f84970882148a01dc01100160094048801f2186431401d8fb706220fcc1fa8755217900ee00580250122008c00f90c30ce602348a78031217a05fc860807903c624cc913889b08e646f432f888a806344cc03987548023002c01280110122403480781831e190046011800b004a004401d805d0cb20114048803103d200fc6b98b6500d900fe01f90ce80bb011402e4053804a1964005403b8016009404880b280633bfc79a84711e650046011800b002200940ee8027008a024401881e900760ffc3b3803fa1ce43a42a8807a8077002c0128659007500c60058025008a024401882a50ed900c600580250cb23cb2013c58907010046011800b004a072c04880c9004e1964151809d002200c40f4803f0a821024275882d21ce24cc874403f8016009401dc09103724342018c00b004a024404e86a31e5a1fb41c991c30f5a20e46a183fd07ea1a3431083ed020a171424b84eb09e236242914027804a20dc0e58023004a002c04880c9007e34f433d82c5027a0594203802703d20fec60c8a5d025600c48228645208500c6829867320a1009e012800b0122027406680118016008c01280450396004401380310cb201bc01182c5058e002c0128659080e007c02281cb033e3cac0f48053038a00ec105405380160094048821f0cf6014a037c0e9038e1b4c18f91a30d3a1a6c2fe86050bea28c424886c70dee10c2029c1cb00460954012801f058a06fc112874118322f9c60d8eeb0cc63f32018c0270022007c005802501222dbc037807d07f600c4397805280fb002c0118027004a01143aa87251c22102a037c00b004a024400f80d2804f00440058023004a0114013805d87d216248fd8381259210c422c83df04861c2437f84d30e3e1a448a086c6804f002c01180250122072c06482c7058a00fc0d48027238a14b406f82ff06660cec800403f858a0b1c02283b301cd00ee1408a068023008c01281cb002224140e481c5058e00fc10540118016008c012801f043e00ec02e865903ba00c4368807d002201bc34e84db0f1240ea037c1cb1a7a01f4203801f033e01bc008407d8062009407b87a702fe337a037c1e9003e144c39b8a5c80bb007c012800b0076008c0488b6f03960324151865900620e4c3d6805309d6184c0bf80f5022a15a4085815708660634381405380160094048801f00de444201dc025106e009a019c58907020772013c01f0016008c012809116de0e4c3c38165033e00440f4926b2075009600f8027003e40140198025003e00ec864875b2181010e046807c807700cc00f8025219200041fa8847015e05ec2b64033803e00ec01290c9217a054c8604025803e002c0128023014e00cc4138031051e4302019c0190e3616240198501171a0f7c35f86e28077007c012800b00461dbc85e4035867204ca012c0ab004900ce36884fd0d31009600f80328017002c804802500a6072c060800b0046027c01d8035200e010c319805c808740a41de8f8c806b38ac16282c7029600d4021403b801600ec0e5802300a6009404f80c10cda401c02ec3f51232232423e8f868077008c0e58053004a052c71582c5058e030401d80439a7a00fe1d9803e804b002c804800b201a002c01288cb200d0096005900d004a010c316800b0161010e005900a804b014c02180d10049010e011850307c6338422f84330c5a072c077840b251a155434c869d0d161c2c38f82c50ad2010c107875d0839010e49381c5140e082c063805c8023007c795400b80a6002c01180430022072c04f80c1219a436c1fa84eb0cda0412021c053001608a402185c10022438c0218053001608a471581cb0046027c043852d0d1e471406f828b05aa0ccc80085d5073a1d12043c0530016010c0088abb207d002e008800b022e010c86f90cd21ba0fd41888fbb010e1cbc86d4087802243340298837007640fc4248f2e8087004400f90be8017014c08b80110046007c86f90dd0ce611c40c18fbb1e5e0de418b8043018a002c04380a30f2e063c11c80a08193072406480e88147023411291a902e5027e38d8e2b029608a40518653058a0a22008c02300a6004404f818a81a3008c0e58ce10a06119422f83e30806193436e85290c2d028e38d814b04520ed432981ff0cf9027e38d814b04521a84329408780160314021809f1115017628183e30222281a008c05d002221ac7e385d121b1) (ReplayFast.packedGroup 6 0x8e0128023001e0fec015802d16ca12c400a811702fe042c00780170c72000428c883b0c2a02d2016c02b004a12c430a82848057045c00990ab0c5242b2011c023004b045c029890116c9008e0078ae509620fec33f4013801600b2007c00f003e008c009800f00161d2c0f3802503f606bc3f38bad003500a621982188047492c007800b0e96004c0078035060a049200dd00f0c5e4052009c66d0026050c04e81bd2495004e336809d09161d640a1400f8046027401f80130092008c01482a5001e07e400d8b6f0056002430a92871d0e071c0cc802f03c24874139865904ae2d941cd838d02fe1c242c484b0805f0a8c00482d5063a44bc408841f096247ec06f806b163500ae024801b008a2dbc02481f9001e3a1c0e388a305461f640f0401b83f20c2430a927b0056001c8f68d6303be071c148801a805707e493d800f00124a1c0e38293052a07840ea82d08027008c014803f008e004c152802b09ee00f40fc8309197a15344af81c5038e0a4c0ba921d03c100ae01f8615007e00a40118199005612c4580875b16ca008c014803f005600bc572805f0026011c32c82710176114416481ab054a07e409c833c805f03dc0718cbc8057011c2c484310dde18542398ae511420662011c029007e008c01e8049005613dc02f402b805200fc011803d009200ac023848b0286017c30a87c30afa160c393802f085a10cc1fa8cfb106644fc0f9817b00ea0bdc042402f807a038402480470f8615f42c187270d121bc4009810b084200bc027814d008100be328865506e20402015c759107a122a011c02b005200fc011848b0c2a00bc38d80190206136c01c80470e2e0b248d885891e723cb435a8f308073122c0218f491e8a00e435a8f4680873cb43968efe805f00fc014802b0046122c30a802f0086114c26783e50946251c26d83f3081612b4214856900963ce477f816d1e61012e7a4831b1e8d010e01f80290056008c2458615008600a2017c03f005200ac0118615008e0a9c79c8f371e5a3cac01786ef07ea235c78a4043805e2404796403992023d12011c091001e07e49438e87038e008c3ac84530a6a040c1f28c5d0d2e0572011c1f9038e0a8c743800f012200e40218c2f009a018c025824f11e20b541ca894908e6121c01184fd003207ec0a1912f101a44fc4bf4063809a07e40218e87001e016c06f81e107320d6c09385151226050a026c1f9185e010c30a8e87001e0244026805b03c2093c1cc835b18ba076c1978139024e14c42f985d30a16193c34c404d801e03fc025cb1b18ba0504411403983f23a1c0e38615250e0244025804d03f2003c16680a5064e0c749368a1b1d3600e447b80930aaa2392026c589059a0204052831d24da057c8e6864f0e0d012e0fc81c705461854943800f012207ec0268169059a0294193831d24da1bbc74d803911ee01d41f980930aaa012c48b88b3205a41fc0ac8f74809b07e40e392870122076c65e80a5059900ae014803f061200ac026848b00c649ec0e382f10242006c1508d1d03b50136015803f03f2122a017cf391e6e3cc43248f2c805700a401f8615061200ac02681f500ba04f403491ef23da01fc16180e10ec6484c36c93290a1e101c39085670a8600ba034c1f5060e14f4033c723242501760ca88dd0f320d8429e404d807e0c2402681950601013601f802900560c240268300805f3cd40178f14809b00a401f91ed000a03843b1931f049e3cd40bc802f9e62053c77f402b8612024400781f91d0e018c086931f23da013458d80070c9e025c2164029807e00bc08b802b00ba003c03381f906121854031814b05e24c7c1cd838d0cda00a412787091636486444440678c6618c487e803d01c201248a7863110ae044c04a810921a616e420d90f9124a403a02ec6311e6900ae08b86311e6a18c4007805f03f24a1c74386150296071c336823525be403c04a82a30fa64b8c02d81e100560ec402e402b838e0a8c0a58043005643e4045800920de0604896405b874a0bf4183402f822e00fc30a8f2f21c619b40178029207e016c0709009007a436c04181f9038e16f4870405b8cda438c0178029207e47b402d806386120c1c743405b8a4219b486f803d035e228408488c30cce0c5473085b921c100a6086819505ee237406e803d0092129c2bf82bd072e453c1168029010100be86f80d900be07e40e382a3005e40fc0a58e87250e19b400781af102222e4897828d05aa0cc40f0805b16b6022c09b802b00bb0d6c166405ba07e402406f90db034601a4870402f85be00bc1a94053907a08c4033805a807f3c9485692530c6218a485390ab007e429426780c2807f42b431890a724a6014c8548589007e3eac240838700ba0f44484403fa152162401f405d8b121d3c0cd851508662514931405589b613a400c90ae80a705fc25f83cf215a18c485386292156494c1178a1b1f561204341402789b613a4013403f808e24748e6403b80163fca01bc50d01aa4854214403587ea1ee426d81af0fce22645d181e70b4900ce21787b7085900c64a7842e805f148489f88bd22be00ba013c0192175009607080a88047011c393857d0711007e006800b022500460ec81a7006d002e49880110016008c0128091004e4034807801f201611c47bf914f006203e200fc00b004a0244011900d003e))) (q (ReplayFast.packedGroup 6 0x4ac0048023000a418c7ae8b89084d007e18480690601006600e800b002a009c011800f0122002400c90a91eca41ac0ac8299054647bc00f4027803a0054011800b0043133c07085891012498c45a805100c22184438855308220c1c22b8656802b000c00a80748033000c820401580160074011800f002a12fc0108185003100860078023024200665388142802b0054011800b0122003c00e80030c2a492c14b8019008e0fec38e806503da01dc240873c803b0074005c00b0006003c11a82470e39002e30a800a803f071c0e482270a790076005801d0046007c1538615001e000c1e0903d004a435a00fc01f0c2a000c01086390cfe14648244021808e000c266875f0c7244fc2398515019e43a47de9041074e43b200ec01d0015007e1fd800e803b000c14b807503f613343d98019008e07b43c5861503e50066011800f054e004e1e081428017002c004800320721334000913f10ca004c00ac00924a5004e004800f215a003401690a5008e07f47d5400d8012008c267823b2151002e853800980160034004801a801700ec004c0090016023c007400b8016000c819400980060024006807480130024006924b0bd6003a008c023017a0584242801280130054004800f03ca004200ac00f03ca00340018bbd175a0b6c3f291432096181c8174009801a07ea002c4db00323592001c00500060054065800901be05fc86d4009802a000c00f8035000a032c004810921b500560028003100a032a004c00f00061c7428c8615046900160018021000a008c00e86150012118c22e8015046a054c86d4021800a008c00e86150012118c22e8015000608d40a9929e803b007c0018034802b037c24d400987ca000c3368009003e005400190a721b618540a990e2802b002426d879b12224a7a004c0090c62008c2dc801f09b6000c00a88570226000c01a90f9201e012459388371ed100563188003004604c41f0879b012a43e480783f300ee221c15680d8801313ec01185a70b3e037c00780170042005430a801d02260f8400484b90caa016c38e8515040a00ac0a2401d801e005c0da801d00ae0bdc3cc82a325b2061c3f840218006429c00fc01f000b19b4001c023001e005c001800508a60f944a383e10816008c22985ff0bee121425684150ede1632002c021001e0014001800707ee006c3dc871d09b613ac28a84d5249500860018142800b00140018023005e050c22991b9006612bc2ff835102c2140c01840058006003c002814307ee00a4001800f0042037c0028143085a10bc02c847304922c4c2938da28043000c00281db0e99001600280228027008c9678453017a099435c8161046e0f72002c6ef0a69000e0118003000a00840098453099e195401e8485027e19f2010c0050006008c30a889d12564bb490483b307760a0c13c93130681004e0098041000a008425f803d0006008c48281c91b26019c16640138046001401084bf007a000c00980dd004d004e0098423004611342108005004212fc01e861501220054001800f002e143c01b80bf08ae003c00b8015017e124401f818f080e00e41768119021e1b642b34039804600e40fb8068807f008c00a800f002e04ec0218559007e0472021c13b004600540078017024e00fe17e803f03864afc1d681a8807f09d40d24039802a008c007801703860784909803f24e61c8c1278d98806f0054007801705ee2374184805d0f324c4c3c2824d09221dc42fa84488043008401b8423055e00e2013c905039207140fa92bf004d00e62118039001d01060118005040600f4001805d038900e61e090ce806f008c0108203086603cc86740278ca61c8c1664021800a005400180230026080c712842d085200f47b28007008e161c48281c50c2a195432b81e303ea1c8c33e81a90c0a0bf4298812302523ef400780ad03120082009c0050006008c009803d0dde0122009c1c50caa07d495f40058006004c0118027000e00dc2398423113a42bc02080392152202426d80048083008c44e826b099e182201bc0130006008c10190a900824294229894707ca227401b40418026010485784e9121a086c0cd40418496008a01cd0a509d20012016c02f2149009e1578023054e00b2002c00f16264292001c003000a001c93185151012136c0238023099e003c013866b21a5009e01184cf120201c2001c005008e008c0078027009200e40018041008a433c0218fbc808b011c30a80451f7242f486b8445108e1e0a022c0470c2a003c0228fc507fe012c3248fc28097008c00c84db0f7101160078043899a44fc0fe40418046003c86990e907fe01040cb80da808319ac00740038046011c0248615000e000c007801708a6128c4a383e508160fcc2fb848f023e04a496c81c703c60da400740278026008c013845309460f941f984db01d642a2013c0132152004c00280471f5610dc266915b227e4294011800f03fa0fdc01383d6800b0abc01182a7000a0adc016403f84ae1dc41d88399017100b600980232152429402a802c8073065405b8306800b008c01c82a7000a00fc30a805b008203dc017900721aa04bc6b84041854e30bc3678307037e0d6c0f0403f80460a9c00980d7215100e6089820f0d82003a01ac6cd214d00be1e0800e805b0fc4007402b864e0cac0e3402380460272012c5210e39) (q (ReplayFast.packedGroup 3 0x18c4001800f25c6185401290fa800b0004207800900690006002800b0012003c0009253007a0124023801100250006002800b003a000401e84f7009100060058017000e109c000918b108e0032003c009003a003c85280070f6242a2003c009214a005c0078009004601541e44005800e001400d40078046002c00e8021004600740058005001e020c0038015200e08bc1e4900a802b000c7ef40058046002c00e8003001e005401380830032001c002891f002e1854824865b2079005e00480032071001e011800f002e03b2002c019003a002c00a8027004602440028615000e47b400f4007800e05fc0444005801e) (ReplayFast.packedGroup 0 0x30d80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38866 : (runProg 6 (evenMask 217) (s38866,get4 s38866 0) p38866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h77 h85 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u52 Z2628 52)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s38866 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3536,(R Z7220 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1029,Z4842,Z1029,Z1029⟩,⟨Z1857,Z5360,Z1857,Z1857⟩,⟨(R u112 Z2479 112),(R Z6202 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3762,(R (R Z7485 u77 77) u119 119),Z320⟩,⟨(R u96 Z1244 96),Z5007,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1996 35),Z5559,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2946,(R (R Z6452 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4033,(R (R Z7686 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1406,Z5116,Z1406,Z1406⟩,⟨Z2168,Z5760,Z2168,Z2168⟩,⟨(R (R Z3153 u117 117) u121 121),Z6737,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z741,Z4565,Z741,Z741⟩,⟨(R u32 Z1578 32),Z5230,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z5990,Z2329,Z2329⟩,⟨Z3352,(R Z7042 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3613,(R Z7269 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨Z1134,Z4892,Z1134,Z1134⟩,⟨Z1899,Z5391,Z1899,Z1899⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6274,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z348,Z3813,Z7549,Z348⟩,⟨(R (R Z1306 u81 81) u121 121),Z5040,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2044 48),Z5586,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),(R (R (R Z6480 u21 21) u85 85) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z561,Z4109,(R Z7808 u119 119),Z561⟩,⟨(R u96 Z1445 96),Z5143,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u35 Z2209 35),Z5794,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3192,(R (R Z6794 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4677,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5259,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6040,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R Z7080 u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3645,(R (R Z7336 u21 21) u85 85),(R Z193 u66 66)⟩,⟨Z1167,Z4921,Z1167,Z1167⟩,⟨Z1941,Z5427,Z1941,Z1941⟩,⟨(R Z2755 u50 50),(R (R Z6334 u77 77) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z378,Z3855,(R (R Z7636 u21 21) u85 85),Z378⟩,⟨Z1340,Z5065,Z1340,Z1340⟩,⟨Z2084,Z5680,Z2084,Z2084⟩,⟨(R u115 Z3043 115),Z6562,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4225,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5168,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u48 Z2247 48),Z5833,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3250,Z6834,Z3250,Z3250⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4745,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1652 96),Z5285,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R Z6104 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3439,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z281,Z3703,(R Z7401 u77 77),Z281⟩,⟨(R u32 Z1206 32),Z4950,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1966,Z5508,Z1966,Z1966⟩,⟨Z2795,(R (R Z6404 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R (R Z7664 u21 21) u85 85),(R u65 Z452 65)⟩,⟨Z1380,Z5086,Z1380,Z1380⟩,⟨Z2140,Z5724,Z2140,Z2140⟩,⟨Z3105,(R Z6675 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z680,Z4361,Z680,Z680⟩,⟨(R u96 Z1546 96),Z5192,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z5865,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3320,(R (R Z6972 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z983 u81 81),Z4777,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5309,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6153 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R Z7178 u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3543,(R (R (R Z7230 u21 21) u74 74) u85 85),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z1039 u116 116),Z4859,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5368,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u112 Z2483 112),(R Z6226 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3767,(R (R Z7502 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1255,Z5015,Z1255,Z1255⟩,⟨(R (R Z2024 u99 99) u119 119),Z5564,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2965,(R (R Z6461 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z539,Z4053,Z7707,Z539⟩,⟨Z1411,Z5126,Z1411,Z1411⟩,⟨Z2183,Z5767,Z2183,Z2183⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z6750 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z747,Z4605,Z747,Z747⟩,⟨(R u32 Z1582 32),Z5236,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6003,Z2338,Z2338⟩,⟨Z3359,(R Z7050 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3617,(R Z7277 u74 74),(R Z166 u3 3)⟩,⟨Z1140,Z4904,Z1140,Z1140⟩,⟨(R (R Z1918 u97 97) u117 117),Z5396,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2682 49),Z6288,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z352,Z3824,(R (R Z7571 u21 21) u85 85),Z352⟩,⟨Z1315,Z5046,Z1315,Z1315⟩,⟨(R u48 Z2050 48),Z5624,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R (R Z6485 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z565,Z4137,Z7816,Z565⟩,⟨(R u96 Z1452 96),Z5147,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,Z5816,Z2227,Z2227⟩,⟨Z3206,(R Z6814 u119 119),Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4713,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5263,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R (R Z6055 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3415,(R Z7091 u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3661,(R (R Z7341 u21 21) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1173,Z4926,Z1173,Z1173⟩,⟨Z1950,Z5453,Z1950,Z1950⟩,⟨Z2774,(R Z6344 u77 77),Z2774,Z2774⟩⟩,⟨⟨Z383,Z3860,(R (R Z7641 u21 21) u85 85),Z383⟩,⟨(R Z1354 u74 74),Z5069,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5687,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3052,(R Z6614 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z622,Z4245,Z622,Z622⟩,⟨(R (R Z1517 u77 77) u85 85),Z5174,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u48 Z2254 48),Z5839,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,(R Z6879 u119 119),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4752,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5289,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),Z6114,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7118,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z288,Z3708,(R (R (R Z7426 u21 21) u77 77) u85 85),Z288⟩,⟨(R u32 Z1215 32),Z4972,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1970,Z5534,Z1970,Z1970⟩,⟨Z2807,Z6424,Z2807,Z2807⟩⟩,⟨⟨Z475,Z3881,(R (R (R Z7669 u21 21) u85 85) u119 119),Z475⟩,⟨Z1389,Z5095,Z1389,Z1389⟩,⟨Z2144,Z5731,Z2144,Z2144⟩,⟨Z3114,(R Z6690 u119 119),Z3114,Z3114⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4405,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1556 96),Z5202,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z5879,Z2295,Z2295⟩,⟨Z3324,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u52 Z999 52),Z4785,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5331,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u48 Z2461 48),Z6160,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3496,(R Z7186 u74 74),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3560,(R (R (R Z7235 u21 21) u74 74) u85 85),(R u65 Z125 65)⟩,⟨Z1108,Z4863,Z1108,Z1108⟩,⟨Z1873,Z5374,Z1873,Z1873⟩,⟨(R u49 Z2501 49),Z6244,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z333,Z3774,(R (R (R Z7508 u21 21) u85 85) u119 119),Z333⟩,⟨Z1281,Z5028,Z1281,Z1281⟩,⟨(R (R Z2028 u99 99) u119 119),Z5571,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2984,(R (R Z6466 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z545,Z4073,Z7713,Z545⟩,⟨(R u32 Z1420 32),Z5132,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2187 u74 74),Z5775,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3179,(R (R Z6760 u74 74) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z768,Z4637,Z768,Z768⟩,⟨(R u96 Z1602 96),Z5247,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2346 u77 77),(R Z6016 u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3378,(R (R Z7056 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3632,(R Z7297 u77 77),Z184⟩,⟨(R Z1144 u85 85),Z4910,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5405,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2693 49),(R Z6300 u77 77),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z357,Z3831,(R (R Z7576 u21 21) u85 85),Z357⟩,⟨Z1324,Z5057,Z1324,Z1324⟩,⟨(R u112 Z2065 112),Z5649,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6490 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4173,Z588,Z588⟩,⟨Z1466,Z5152,Z1466,Z1466⟩,⟨(R Z2236 u99 99),Z5825,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3211,(R (R Z6822 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1644 96),Z5267,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6074,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3422,Z7099,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z263,Z3668,Z7357,Z263⟩,⟨(R Z1195 u85 85),Z4931,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1955,Z5480,Z1955,Z1955⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6356 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z395,Z3866,(R (R Z7647 u21 21) u85 85),Z395⟩,⟨(R Z1358 u74 74),Z5074,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2122,Z5702,Z2122,Z2122⟩,⟨Z3081,Z6622,Z3081,Z3081⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4281,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5181,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z5848,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4760,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1723,Z5298,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,Z7126,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3719,(R (R (R Z7431 u21 21) u77 77) u85 85),(R Z295 u66 66)⟩,⟨(R u32 Z1221 32),Z4985,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1976,Z5540,Z1976,Z1976⟩,⟨Z2840,Z6438,Z2840,Z2840⟩⟩,⟨⟨(R Z482 u9 9),Z3886,(R (R (R Z7678 u21 21) u85 85) u119 119),(R Z482 u9 9)⟩,⟨Z1397,Z5101,Z1397,Z1397⟩,⟨Z2154,Z5744,Z2154,Z2154⟩,⟨(R Z3126 u57 57),(R Z6698 u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4473,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1560 96),Z5217,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,Z5951,Z2312,Z2312⟩,⟨Z3328,Z6985,Z3328,Z3328⟩⟩,⟨⟨(R u52 Z1009 52),Z4799,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5336,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z6176 u74 74) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,(R (R Z7192 u74 74) u77 77),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3572,(R Z7246 u74 74),Z158⟩,⟨(R Z1116 u21 21),Z4876,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5378,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 Z2645 52),Z6250,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z340,Z3799,Z7512,Z340⟩,⟨(R Z1301 u81 81),Z5034,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2035 48),Z5576,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6474 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z557,Z4093,(R Z7729 u119 119),Z557⟩,⟨(R u32 Z1431 32),Z5138,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2203 35),Z5784,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3184,Z6772,Z3184,Z3184⟩⟩,⟨⟨(R Z774 u77 77),Z4657,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5253,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6032,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3392,(R Z7064 u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3639,(R (R Z7320 u21 21) u85 85),(R Z188 u66 66)⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨Z1930,Z5413,Z1930,Z1930⟩,⟨Z2748,(R Z6310 u77 77),Z2748,Z2748⟩⟩,⟨⟨Z366,Z3848,Z7615,Z366⟩,⟨Z1333,Z5061,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z5668,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u115 Z3033 115),Z6532,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z600,Z4201,Z600,Z600⟩,⟨Z1485,Z5160,Z1485,Z1485⟩,⟨(R Z2240 u99 99),Z5829,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3234,(R (R Z6827 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4739,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5272,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6092,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,(R (R Z7108 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3677,Z7370,(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1199 u119 119),Z4936,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1959,Z5495,Z1959,Z1959⟩,⟨(R Z2786 u114 114),Z6400,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z404,Z3873,(R (R Z7651 u21 21) u85 85),Z404⟩,⟨Z1371,Z5080,Z1371,Z1371⟩,⟨(R (R Z2135 u97 97) u121 121),Z5708,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3100 u116 116),(R Z6640 u119 119),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z676,Z4301,Z676,Z676⟩,⟨(R u32 Z1532 32),Z5185,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z5858,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u115 Z971 115),Z4768,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5304,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6130,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,(R Z7167 u119 119),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z300,Z3758,(R Z7437 u77 77),Z300⟩,⟨(R u96 Z1236 96),Z4996,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u35 Z1988 35),Z5545,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R Z2887 u116 116) u119 119),Z6448,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z518,Z3989,(R (R (R Z7682 u21 21) u85 85) u119 119),Z518⟩,⟨Z1401,Z5109,Z1401,Z1401⟩,⟨Z2162,Z5749,Z2162,Z2162⟩,⟨Z3135,(R (R Z6719 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z737,Z4501,Z737,Z737⟩,⟨(R u32 Z1574 32),Z5225,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,Z5966,Z2316,Z2316⟩,⟨Z3337,(R Z7037 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z1018,Z4818,Z1018,Z1018⟩,⟨(R u52 (R u35 Z1826 35) 52),Z5353,(R u52 (R u35 Z1826 35) 52),(R u52 (R u35 Z1826 35) 52)⟩,⟨(R u112 Z2475 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3510,(R Z7212 u74 74),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7224 u74 74),(R u65 Z24 65)⟩,⟨Z1036,Z4847,Z1036,Z1036⟩,⟨Z1859,Z5361,Z1859,Z1859⟩,⟨(R u112 Z2480 112),(R Z6214 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3763,(R (R Z7489 u21 21) u85 85),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5012,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1997,Z5560,Z1997,Z1997⟩,⟨Z2958,(R (R Z6453 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4037,(R (R Z7687 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨Z1407,Z5120,Z1407,Z1407⟩,⟨Z2170,Z5761,Z2170,Z2170⟩,⟨(R Z3154 u121 121),(R Z6744 u119 119),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z743,Z4573,Z743,Z743⟩,⟨(R u32 Z1579 32),Z5233,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,Z5992,Z2332,Z2332⟩,⟨Z3353,(R Z7043 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3614,(R Z7270 u74 74),(R (R Z163 u2 2) u3 3)⟩,⟨Z1137,Z4899,Z1137,Z1137⟩,⟨Z1901,Z5393,Z1901,Z1901⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R Z6278 u119 119),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z349,Z3820,(R (R Z7567 u21 21) u85 85),Z349⟩,⟨Z1307,Z5041,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z5592,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,(R (R Z6481 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z562,Z4113,Z7810,Z562⟩,⟨(R u96 Z1446 96),Z5144,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2212,Z5810,Z2212,Z2212⟩,⟨Z3193,Z6796,Z3193,Z3193⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4681,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5260,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),(R Z6044 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,Z7082,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3647,(R (R Z7338 u21 21) u85 85),(R u65 Z221 65)⟩,⟨Z1168,Z4922,Z1168,Z1168⟩,⟨Z1943,Z5429,Z1943,Z1943⟩,⟨(R Z2756 u50 50),(R (R Z6336 u77 77) u119 119),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z379,Z3856,(R (R Z7638 u21 21) u85 85),Z379⟩,⟨Z1342,Z5066,Z1342,Z1342⟩,⟨(R (R Z2105 u9 9) u33 33),Z5681,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3044,Z6566,Z3044,Z3044⟩⟩,⟨⟨Z616,Z4229,Z616,Z616⟩,⟨(R Z1514 u85 85),Z5170,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2248 48),Z5834,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3260,(R Z6835 u119 119),Z3260,Z3260⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4746,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5286,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z6106,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3441,(R (R Z7115 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z282,Z3704,(R (R (R Z7411 u21 21) u77 77) u85 85),Z282⟩,⟨(R u32 Z1209 32),Z4951,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1967,Z5521,Z1967,Z1967⟩,⟨Z2796,Z6410,Z2796,Z2796⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3878,(R (R Z7665 u21 21) u85 85),(R (R Z455 u74 74) u77 77)⟩,⟨Z1381,Z5087,Z1381,Z1381⟩,⟨Z2141,Z5727,Z2141,Z2141⟩,⟨Z3107,(R Z6676 u119 119),Z3107,Z3107⟩⟩,⟨⟨Z694,Z4381,Z694,Z694⟩,⟨(R u96 Z1547 96),Z5196,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z5869,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3321,(R (R Z6974 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z989,Z4778,Z989,Z989⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5312,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2437 112),(R Z6154 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3491,(R Z7181 u74 74),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3553,(R (R (R Z7231 u21 21) u74 74) u85 85),(R u65 Z115 65)⟩,⟨(R Z1040 u116 116),Z4860,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5369,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u112 Z2484 112),(R Z6230 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z329,Z3769,(R (R Z7504 u21 21) u85 85),Z329⟩,⟨(R (R Z1278 u9 9) u57 57),Z5016,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2025 u99 99),Z5565,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6462 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z4057,(R Z7708 u119 119),Z541⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨(R Z2184 u74 74),Z5768,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3158,(R Z6751 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4609,Z748,Z748⟩,⟨(R u96 Z1599 96),Z5240,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2343 u77 77),Z6004,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3372,(R Z7051 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z173,Z3618,(R (R Z7283 u74 74) u119 119),Z173⟩,⟨Z1141,Z4905,Z1141,Z1141⟩,⟨(R Z1919 u97 97),Z5397,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2686 49),Z6292,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z353,Z3825,(R (R Z7573 u21 21) u85 85),Z353⟩,⟨Z1316,Z5052,Z1316,Z1316⟩,⟨(R u112 Z2058 112),Z5627,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,(R (R Z6486 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z567,Z4141,(R Z7845 u119 119),Z567⟩,⟨(R u96 Z1456 96),Z5149,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,Z5817,Z2228,Z2228⟩,⟨Z3207,(R (R Z6818 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4717,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1640 32),Z5264,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3417,(R (R Z7095 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z247,Z3663,(R (R Z7342 u21 21) u85 85),Z247⟩,⟨(R Z1174 u21 21),Z4927,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨Z2775,(R Z6348 u77 77),Z2775,Z2775⟩⟩,⟨⟨Z385,Z3861,(R (R Z7642 u21 21) u85 85),Z385⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨Z2110,Z5692,Z2110,Z2110⟩,⟨(R u52 Z3054 52),(R Z6615 u119 119),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z628,Z4249,Z628,Z628⟩,⟨(R (R Z1518 u77 77) u85 85),Z5177,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u48 Z2255 48),Z5840,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6887,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z4754,Z936,Z936⟩,⟨(R u96 Z1657 96),Z5291,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),Z6118,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7120,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z289,Z3710,(R (R (R Z7427 u21 21) u77 77) u85 85),Z289⟩,⟨(R u32 Z1216 32),Z4973,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1971,Z5537,Z1971,Z1971⟩,⟨(R Z2808 u51 51),Z6430,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z478,Z3882,(R (R Z7670 u21 21) u85 85),Z478⟩,⟨Z1390,Z5096,Z1390,Z1390⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨Z3115,(R Z6692 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4409,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1557 96),Z5203,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2302,(R Z5887 u74 74),Z2302,Z2302⟩,⟨Z3325,(R (R Z6979 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u52 Z1002 52),Z4789,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5332,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u48 Z2462 48),Z6162,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3498,(R (R Z7188 u74 74) u77 77),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3561,(R (R (R Z7236 u21 21) u74 74) u85 85),(R u65 Z126 65)⟩,⟨Z1113,Z4864,Z1113,Z1113⟩,⟨Z1874,Z5375,Z1874,Z1874⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6245 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z334,Z3793,(R (R Z7509 u21 21) u85 85),Z334⟩,⟨Z1283,Z5029,Z1283,Z1283⟩,⟨(R (R Z2029 u99 99) u119 119),Z5573,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2985,(R (R Z6467 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z548,Z4077,(R Z7714 u119 119),Z548⟩,⟨(R u32 Z1425 32),Z5133,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),Z5776,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3180,(R Z6762 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R Z771 u77 77),Z4645,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1603 96),Z5248,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2347 u77 77),Z6020,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3633,(R (R Z7308 u21 21) u85 85),Z185⟩,⟨(R Z1145 u85 85),Z4911,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1924,Z5406,Z1924,Z1924⟩,⟨(R u49 Z2698 49),(R (R (R Z6301 u21 21) u77 77) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z359,Z3842,(R (R Z7577 u21 21) u85 85),Z359⟩,⟨Z1326,Z5058,Z1326,Z1326⟩,⟨(R u112 Z2067 112),Z5658,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u115 Z3030 115),(R (R Z6492 u21 21) u85 85),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z590,Z4177,Z590,Z590⟩,⟨Z1472,Z5153,Z1472,Z1472⟩,⟨(R Z2237 u99 99),Z5826,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3222,(R (R Z6824 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4734,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1645 96),Z5269,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6076,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z7100,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z267,Z3670,(R Z7358 u119 119),Z267⟩,⟨(R (R Z1196 u85 85) u119 119),Z4932,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1956,Z5484,Z1956,Z1956⟩,⟨(R (R Z2782 u114 114) u117 117),Z6358,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z400,Z3868,(R (R (R Z7648 u21 21) u85 85) u119 119),Z400⟩,⟨(R Z1359 u74 74),Z5076,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5704,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3082,Z6634,Z3082,Z3082⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4285,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5182,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z5849,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6920 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4761,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5301,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2429 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,(R Z7133 u119 119),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3733,(R (R (R Z7432 u21 21) u77 77) u85 85),(R Z296 u66 66)⟩,⟨(R u96 Z1229 96),Z4992,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨(R u52 Z2841 52),Z6440,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3973,(R (R Z7679 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨Z1398,Z5104,Z1398,Z1398⟩,⟨Z2156,Z5745,Z2156,Z2156⟩,⟨(R Z3130 u57 57),(R Z6700 u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z724,Z4485,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5220,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,Z5956,Z2313,Z2313⟩,⟨Z3331,(R Z7018 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z1010,Z4805,Z1010,Z1010⟩,⟨Z1818,Z5337,Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R Z6182 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3575,(R Z7255 u74 74),Z159⟩,⟨(R Z1119 u21 21),Z4879,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5381,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 Z2646 52),Z6254,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z342,Z3800,Z7524,Z342⟩,⟨(R (R Z1302 u81 81) u121 121),Z5035,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2038 48),Z5581,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6476 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z558,Z4097,(R Z7763 u119 119),Z558⟩,⟨(R u32 Z1432 32),Z5139,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u35 Z2204 35),Z5785,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3189,Z6777,Z3189,Z3189⟩⟩,⟨⟨Z775,Z4661,Z775,Z775⟩,⟨(R u96 Z1607 96),Z5256,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R Z6034 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,(R (R (R Z7070 u21 21) u77 77) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3641,(R (R Z7332 u21 21) u85 85),(R Z189 u66 66)⟩,⟨Z1158,Z4915,Z1158,Z1158⟩,⟨Z1931,Z5414,Z1931,Z1931⟩,⟨Z2749,(R Z6318 u77 77),Z2749,Z2749⟩⟩,⟨⟨Z374,Z3849,(R Z7627 u119 119),Z374⟩,⟨Z1335,Z5062,Z1335,Z1335⟩,⟨(R u112 Z2074 112),Z5669,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u115 Z3034 115),Z6538,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z601,Z4205,Z601,Z601⟩,⟨(R Z1488 u21 21),Z5164,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R Z2241 u99 99),Z5830,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3235,(R (R Z6828 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4741,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5273,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6094,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,(R (R Z7110 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3697,Z7372,(R Z273 u2 2)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4940,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1960,Z5497,Z1960,Z1960⟩,⟨Z2789,(R (R Z6401 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z405,Z3874,(R (R Z7660 u21 21) u85 85),Z405⟩,⟨Z1374,Z5081,Z1374,Z1374⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨Z3101,Z6644,Z3101,Z3101⟩⟩,⟨⟨Z677,Z4309,Z677,Z677⟩,⟨(R u32 Z1533 32),Z5186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z5859,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3317,(R (R Z6947 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u115 Z972 115),Z4769,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1749,Z5305,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6138,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,(R Z7168 u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z308,Z3759,(R Z7467 u77 77),Z308⟩,⟨(R u96 Z1238 96),Z4998,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1989 35),Z5547,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R Z2888 u116 116) u119 119),(R (R Z6449 u21 21) u85 85),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z519,Z3993,(R (R (R Z7683 u21 21) u85 85) u119 119),Z519⟩,⟨Z1402,Z5110,Z1402,Z1402⟩,⟨Z2164,Z5756,Z2164,Z2164⟩,⟨Z3141,Z6734,Z3141,Z3141⟩⟩,⟨⟨Z738,Z4509,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5227,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z5978,Z2318,Z2318⟩,⟨Z3339,(R Z7039 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z1021,Z4819,Z1021,Z1021⟩,⟨(R u52 (R u35 Z1828 35) 52),Z5356,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R u112 Z2476 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R Z7213 u74 74),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R (R (R Z7227 u21 21) u74 74) u85 85),(R u65 Z25 65)⟩,⟨(R Z1037 u116 116),Z4848,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5362,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u112 Z2481 112),(R (R Z6218 u74 74) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3764,Z7491,(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5013,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z5562,Z2007,Z2007⟩,⟨Z2959,(R (R Z6454 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4041,(R Z7693 u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨Z1408,Z5122,Z1408,Z1408⟩,⟨Z2176,Z5764,Z2176,Z2176⟩,⟨(R Z3155 u117 117),Z6746,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z745,Z4577,Z745,Z745⟩,⟨(R u32 Z1580 32),Z5234,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z5998,Z2333,Z2333⟩,⟨Z3355,(R Z7045 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3615,(R (R Z7274 u74 74) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1138,Z4900,Z1138,Z1138⟩,⟨Z1906,Z5394,Z1906,Z1906⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z6280 u119 119),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z350,Z3821,(R (R Z7568 u21 21) u85 85),Z350⟩,⟨Z1309,Z5043,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z5597,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R (R Z6482 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z563,Z4117,Z7811,Z563⟩,⟨(R u96 Z1450 96),Z5145,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,Z5813,Z2218,Z2218⟩,⟨Z3202,(R (R Z6806 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4689,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5261,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3412,(R (R Z7083 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3649,(R (R (R Z7339 u21 21) u85 85) u119 119),(R u65 Z227 65)⟩,⟨(R Z1169 u21 21),Z4923,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1945,Z5430,Z1945,Z1945⟩,⟨(R Z2757 u50 50),(R Z6340 u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z380,Z3858,(R (R (R Z7639 u21 21) u85 85) u119 119),Z380⟩,⟨Z1348,Z5067,Z1348,Z1348⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5685,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3045 115),Z6602,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4237,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1515 u77 77),Z5172,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2249 48),Z5837,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3261 u119 119),(R Z6844 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4749,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5287,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),(R Z6110 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3445,(R (R Z7116 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z283,Z3706,(R (R (R Z7423 u21 21) u77 77) u85 85),Z283⟩,⟨(R u32 Z1210 32),Z4960,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z5524,Z1968,Z1968⟩,⟨Z2797,Z6418,Z2797,Z2797⟩⟩,⟨⟨Z471,Z3879,(R (R Z7666 u21 21) u85 85),Z471⟩,⟨Z1385,Z5091,Z1385,Z1385⟩,⟨Z2142,Z5728,Z2142,Z2142⟩,⟨Z3108,Z6682,Z3108,Z3108⟩⟩,⟨⟨Z695,Z4389,Z695,Z695⟩,⟨(R u96 Z1548 96),Z5197,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z5870,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3322,(R (R Z6975 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z992,Z4779,Z992,Z992⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5328,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2456 48),(R Z6156 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R (R Z7184 u74 74) u119 119),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3555,(R (R (R Z7233 u21 21) u74 74) u85 85),(R u65 Z116 65)⟩,⟨(R Z1041 u116 116),Z4861,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1870 u116 116),Z5370,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2485 112),(R Z6236 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z331,Z3771,(R (R Z7505 u21 21) u85 85),Z331⟩,⟨(R (R Z1279 u9 9) u57 57),Z5017,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5566,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6464 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z4065,Z7709,Z542⟩,⟨(R u32 Z1418 32),Z5128,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2185 u74 74),Z5770,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3163,(R (R (R Z6752 u21 21) u74 74) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z749,Z4613,Z749,Z749⟩,⟨(R u96 Z1600 96),Z5241,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2344 u77 77),Z6012,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3373,(R Z7052 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z174,Z3619,(R (R Z7288 u74 74) u119 119),Z174⟩,⟨(R Z1142 u85 85),Z4907,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5402,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u49 Z2687 49),(R Z6294 u77 77),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z354,Z3829,(R (R (R Z7574 u21 21) u85 85) u119 119),Z354⟩,⟨Z1317,Z5053,Z1317,Z1317⟩,⟨(R u112 Z2061 112),Z5629,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6488 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z568,Z4161,Z568,Z568⟩,⟨(R u96 Z1457 96),Z5150,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2231,Z5819,Z2231,Z2231⟩,⟨Z3208,(R (R Z6819 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4721,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5265,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6062,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3418,Z7096,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z261,Z3665,Z7345,Z261⟩,⟨Z1180,Z4929,Z1180,Z1180⟩,⟨Z1953,Z5464,Z1953,Z1953⟩,⟨Z2776,(R (R Z6353 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z386,Z3863,(R (R Z7644 u21 21) u85 85),Z386⟩,⟨(R Z1356 u74 74),Z5071,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2113,Z5694,Z2113,Z2113⟩,⟨(R u52 Z3067 52),(R Z6616 u119 119),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z634,Z4257,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5178,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z5841,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6889 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4757,Z941,Z941⟩,⟨(R u96 Z1658 96),Z5292,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z6120,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,(R Z7124 u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z293,Z3713,(R (R (R Z7429 u21 21) u77 77) u85 85),Z293⟩,⟨(R u32 Z1218 32),Z4975,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z5538,Z1972,Z1972⟩,⟨(R Z2810 u51 51),(R Z6434 u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3883,(R (R Z7671 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨Z1394,Z5097,Z1394,Z1394⟩,⟨Z2146,Z5738,Z2146,Z2146⟩,⟨Z3120,(R Z6694 u119 119),Z3120,Z3120⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4417,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1558 96),Z5206,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,(R (R Z5907 u21 21) u85 85),Z2304,Z2304⟩,⟨Z3326,(R (R Z6980 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u52 Z1005 52),Z4793,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5333,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2465 48),Z6168,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3500,(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3564,(R (R (R Z7237 u21 21) u74 74) u85 85),(R u65 Z128 65)⟩,⟨Z1114,Z4866,Z1114,Z1114⟩,⟨Z1879,Z5376,Z1879,Z1879⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6246 u21 21) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z335,Z3794,(R (R Z7510 u21 21) u85 85),Z335⟩,⟨Z1286,Z5030,Z1286,Z1286⟩,⟨Z2030,Z5574,Z2030,Z2030⟩,⟨Z2988,(R (R Z6468 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z550,Z4081,(R Z7723 u119 119),Z550⟩,⟨(R u32 Z1426 32),Z5136,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z5777,Z2189,Z2189⟩,⟨Z3181,(R (R Z6767 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z772 u77 77),Z4649,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1604 96),Z5250,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z6022,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z186,Z3635,Z7310,Z186⟩,⟨(R Z1146 u85 85),Z4912,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1925,Z5407,Z1925,Z1925⟩,⟨(R Z2705 u21 21),(R (R (R Z6302 u21 21) u77 77) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩⟩,⟨⟨Z360,Z3843,Z7590,Z360⟩,⟨Z1327,Z5059,Z1327,Z1327⟩,⟨(R u112 Z2070 112),Z5661,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3031,Z6522,Z3031,Z3031⟩⟩,⟨⟨Z591,Z4181,Z591,Z591⟩,⟨Z1478,Z5155,Z1478,Z1478⟩,⟨Z2238,Z5827,Z2238,Z2238⟩,⟨Z3226,(R (R (R Z6825 u21 21) u85 85) u119 119),Z3226,Z3226⟩⟩,⟨⟨Z883,Z4735,Z883,Z883⟩,⟨(R u96 Z1646 96),Z5270,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6082,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,(R Z7103 u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3672,Z7359,(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4933,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1957,Z5487,Z1957,Z1957⟩,⟨(R (R Z2783 u114 114) u117 117),Z6394,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z401,Z3869,(R (R Z7649 u21 21) u85 85),Z401⟩,⟨Z1360,Z5077,Z1360,Z1360⟩,⟨(R (R Z2133 u97 97) u121 121),Z5706,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3094,Z6636,Z3094,Z3094⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4289,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5183,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z5852,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6922,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z4763,Z967,Z967⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5302,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6126,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3741,(R (R (R Z7433 u21 21) u77 77) u85 85),(R Z298 u66 66)⟩,⟨(R u96 Z1232 96),Z4994,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u35 Z1978 35),Z5543,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u52 Z2847 52),Z6442,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3981,(R (R Z7680 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨Z1399,Z5107,Z1399,Z1399⟩,⟨Z2158,Z5746,Z2158,Z2158⟩,⟨(R Z3131 u57 57),Z6702,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z735,Z4489,Z735,Z735⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨Z2314,Z5958,Z2314,Z2314⟩,⟨Z3333,(R Z7032 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z1016,Z4812,Z1016,Z1016⟩,⟨(R u52 (R u35 Z1821 35) 52),Z5338,(R u52 (R u35 Z1821 35) 52),(R u52 (R u35 Z1821 35) 52)⟩,⟨(R u112 Z2473 112),(R Z6184 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,(R Z7205 u74 74),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3579,(R Z7267 u74 74),Z160⟩,⟨Z1121,Z4885,Z1121,Z1121⟩,⟨(R (R Z1896 u5 5) u33 33),Z5389,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u52 Z2647 52),Z6262,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z346,Z3806,(R Z7527 u119 119),Z346⟩,⟨(R (R Z1304 u81 81) u121 121),Z5036,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u48 Z2039 48),Z5582,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z6477 u21 21) u85 85) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z559,Z4101,(R Z7765 u119 119),Z559⟩,⟨(R u96 Z1440 96),Z5141,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z5787,Z2205,Z2205⟩,⟨Z3190,(R (R (R Z6781 u21 21) u77 77) u85 85),Z3190,Z3190⟩⟩,⟨⟨Z777,Z4669,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5257,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),(R Z6036 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R Z7074 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3642,(R (R Z7333 u21 21) u85 85),(R Z190 u66 66)⟩,⟨Z1165,Z4916,Z1165,Z1165⟩,⟨Z1934,Z5416,Z1934,Z1934⟩,⟨Z2750,(R Z6320 u77 77),Z2750,Z2750⟩⟩,⟨⟨Z375,Z3852,(R (R Z7633 u21 21) u85 85),Z375⟩,⟨Z1337,Z5063,Z1337,Z1337⟩,⟨(R u112 Z2076 112),Z5671,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,Z6542,Z3035,Z3035⟩⟩,⟨⟨(R Z612 u74 74),Z4213,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1499,Z5166,Z1499,Z1499⟩,⟨Z2242,Z5831,Z2242,Z2242⟩,⟨Z3236,Z6829,Z3236,Z3236⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4743,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5280,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6098,Z2401,Z2401⟩,⟨Z3434,(R (R Z7111 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z276,Z3699,Z7380,Z276⟩,⟨Z1201,Z4942,Z1201,Z1201⟩,⟨Z1962,Z5502,Z1962,Z1962⟩,⟨Z2790,(R (R Z6402 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R (R Z7662 u21 21) u85 85),(R u65 Z446 65)⟩,⟨Z1375,Z5082,Z1375,Z1375⟩,⟨Z2138,Z5713,Z2138,Z2138⟩,⟨(R Z3103 u116 116),Z6646,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z678,Z4333,Z678,Z678⟩,⟨(R u32 Z1534 32),Z5188,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z5861,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,(R (R Z6959 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u115 Z980 115),Z4773,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5306,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),Z6142,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3467,(R Z7174 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z309,Z3760,(R (R Z7470 u77 77) u119 119),Z309⟩,⟨(R u96 Z1241 96),Z5000,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1990 35),Z5548,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R Z2891 u116 116) u119 119),(R (R Z6450 u21 21) u85 85),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z522,Z4009,(R (R (R Z7684 u21 21) u85 85) u119 119),Z522⟩,⟨Z1403,Z5113,Z1403,Z1403⟩,⟨Z2165,Z5757,Z2165,Z2165⟩,⟨Z3147,Z6735,Z3147,Z3147⟩⟩,⟨⟨Z739,Z4541,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5228,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R (R Z5981 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3341,(R Z7040 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z1023,Z4820,Z1023,Z1023⟩,⟨(R u52 Z1832 52),Z5357,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u112 Z2477 112),(R Z6190 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R (R (R Z7228 u21 21) u74 74) u85 85),(R u65 Z28 65)⟩,⟨(R Z1038 u116 116),Z4854,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1867 u99 99) u116 116),Z5363,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u112 Z2482 112),(R Z6224 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3765,(R (R Z7501 u21 21) u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1254,Z5014,Z1254,Z1254⟩,⟨Z2018,Z5563,Z2018,Z2018⟩,⟨Z2962,(R (R Z6456 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4049,Z7705,(R (R Z538 u3 3) u9 9)⟩,⟨Z1409,Z5124,Z1409,Z1409⟩,⟨Z2179,Z5765,Z2179,Z2179⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z6748 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z746,Z4585,Z746,Z746⟩,⟨(R u32 Z1581 32),Z5235,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6002,Z2335,Z2335⟩,⟨Z3357,(R (R Z7049 u74 74) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3616,(R Z7276 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1139,Z4903,Z1139,Z1139⟩,⟨Z1912,Z5395,Z1912,Z1912⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6284,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z351,Z3823,(R (R Z7570 u21 21) u85 85),Z351⟩,⟨Z1312,Z5045,Z1312,Z1312⟩,⟨(R u48 Z2048 48),Z5603,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R (R Z6484 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z564,Z4121,(R Z7812 u119 119),Z564⟩,⟨(R u96 Z1451 96),Z5146,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,Z5815,Z2219,Z2219⟩,⟨Z3205,Z6808,Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4709,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5262,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3413,Z7085,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3651,(R (R Z7340 u21 21) u85 85),(R u65 Z233 65)⟩,⟨(R Z1172 u21 21),Z4924,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1948,Z5452,Z1948,Z1948⟩,⟨(R Z2759 u50 50),(R Z6342 u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z382,Z3859,(R (R Z7640 u21 21) u85 85),Z382⟩,⟨Z1351,Z5068,Z1351,Z1351⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5686,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3048 u121 121),(R Z6613 u119 119),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z621,Z4241,Z621,Z621⟩,⟨(R (R Z1516 u77 77) u85 85),Z5173,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2253 48),Z5838,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3262 u119 119),(R Z6865 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4751,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5288,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),(R Z6112 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,(R (R Z7117 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z287,Z3707,(R (R (R Z7424 u21 21) u77 77) u85 85),Z287⟩,⟨(R u32 Z1212 32),Z4971,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1969,Z5525,Z1969,Z1969⟩,⟨Z2801,Z6422,Z2801,Z2801⟩⟩,⟨⟨Z472,Z3880,(R (R Z7668 u21 21) u85 85),Z472⟩,⟨Z1388,Z5093,Z1388,Z1388⟩,⟨Z2143,Z5730,Z2143,Z2143⟩,⟨Z3109,Z6686,Z3109,Z3109⟩⟩,⟨⟨Z697,Z4397,Z697,Z697⟩,⟨(R u96 Z1549 96),Z5201,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2292,Z5871,Z2292,Z2292⟩,⟨Z3323,(R (R Z6977 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u52 Z993 52),Z4784,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u35 Z1770 35),Z5330,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2457 48),Z6158,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z7185 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3559,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R u65 Z117 65)⟩,⟨Z1095,Z4862,Z1095,Z1095⟩,⟨Z1871,Z5373,Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z6238,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z332,Z3773,(R (R Z7507 u21 21) u85 85),Z332⟩,⟨(R (R Z1280 u9 9) u57 57),Z5019,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2027 u119 119),Z5570,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6465 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4069,Z7710,Z544⟩,⟨(R u32 Z1419 32),Z5131,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2186 u74 74),Z5772,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3176,(R Z6757 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z767,Z4633,Z767,Z767⟩,⟨(R u96 Z1601 96),Z5242,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2345 u77 77),(R Z6014 u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3375,Z7055,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z177,Z3620,(R (R (R Z7295 u21 21) u77 77) u85 85),Z177⟩,⟨(R Z1143 u85 85),Z4909,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5404,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2692 49),(R Z6298 u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z356,Z3830,(R (R Z7575 u21 21) u85 85),Z356⟩,⟨Z1321,Z5056,Z1321,Z1321⟩,⟨(R u112 Z2064 112),Z5634,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6489 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z579,Z4165,Z579,Z579⟩,⟨(R u96 Z1458 96),Z5151,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z5824,Z2234,Z2234⟩,⟨Z3210,(R (R Z6821 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4725,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1643 96),Z5266,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6064,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3420,Z7097,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z262,Z3666,Z7355,Z262⟩,⟨Z1191,Z4930,Z1191,Z1191⟩,⟨Z1954,Z5473,Z1954,Z1954⟩,⟨Z2780,(R (R Z6354 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z391,Z3864,(R (R Z7645 u21 21) u85 85),Z391⟩,⟨(R Z1357 u74 74),Z5072,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2116,Z5695,Z2116,Z2116⟩,⟨Z3075,Z6618,Z3075,Z3075⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4273,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),Z5179,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z5842,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6899,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4758,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u48 Z2411 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,Z7125,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3715,(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),(R Z294 u66 66)⟩,⟨(R u32 Z1219 32),Z4979,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1974,Z5539,Z1974,Z1974⟩,⟨(R Z2813 u51 51),(R Z6436 u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3885,(R (R Z7672 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨Z1396,Z5100,Z1396,Z1396⟩,⟨Z2151,Z5743,Z2151,Z2151⟩,⟨Z3121,(R Z6696 u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z721 u77 77),Z4445,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1559 96),Z5211,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,Z5934,Z2305,Z2305⟩,⟨Z3327,(R (R Z6981 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u52 Z1008 52),Z4794,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5334,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2466 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3501,(R (R Z7191 u74 74) u77 77),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3566,(R Z7241 u74 74),Z141⟩,⟨Z1115,Z4875,Z1115,Z1115⟩,⟨(R Z1892 u33 33),Z5377,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R (R u115 (R Z2626 u99 99) 115) u116 116) u119 119),(R (R Z6248 u21 21) u85 85),(R (R (R u115 (R Z2626 u99 99) 115) u116 116) u119 119),(R (R (R u115 (R Z2626 u99 99) 115) u116 116) u119 119)⟩⟩,⟨⟨Z336,Z3795,(R (R Z7511 u21 21) u85 85),Z336⟩,⟨Z1292,Z5032,Z1292,Z1292⟩,⟨(R u48 Z2032 48),Z5575,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,(R (R Z6473 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z551,Z4089,(R Z7728 u119 119),Z551⟩,⟨(R u32 Z1430 32),Z5137,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u35 Z2200 35),Z5778,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3182,Z6769,Z3182,Z3182⟩⟩,⟨⟨(R Z773 u77 77),Z4653,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1605 96),Z5251,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6030,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z187,Z3637,Z7318,Z187⟩,⟨Z1147,Z4913,Z1147,Z1147⟩,⟨Z1929,Z5412,Z1929,Z1929⟩,⟨Z2734,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z365,Z3847,Z7594,Z365⟩,⟨Z1329,Z5060,Z1329,Z1329⟩,⟨(R u112 Z2071 112),Z5666,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,Z6528,Z3032,Z3032⟩⟩,⟨⟨Z599,Z4197,Z599,Z599⟩,⟨Z1482,Z5156,Z1482,Z1482⟩,⟨(R Z2239 u99 99),Z5828,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3233,(R (R Z6826 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z894,Z4737,Z894,Z894⟩,⟨(R u96 Z1647 96),Z5271,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6084,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3430,(R (R Z7107 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3675,Z7360,(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4935,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1958,Z5488,Z1958,Z1958⟩,⟨(R (R Z2785 u114 114) u117 117),Z6398,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z3870,(R (R Z7650 u21 21) u85 85),Z403⟩,⟨Z1364,Z5078,Z1364,Z1364⟩,⟨(R (R Z2134 u97 97) u121 121),Z5707,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z3099 u116 116),(R Z6638 u119 119),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z671,Z4297,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5184,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z5857,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6928 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u115 Z969 115),Z4767,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5303,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6127,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,Z7166,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3756,(R Z7434 u77 77),(R Z299 u66 66)⟩,⟨(R u96 Z1235 96),Z4995,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u35 Z1984 35),Z5544,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2864,Z6444,Z2864,Z2864⟩⟩,⟨⟨Z512,Z3985,(R (R Z7681 u21 21) u85 85),Z512⟩,⟨Z1400,Z5108,Z1400,Z1400⟩,⟨Z2159,Z5747,Z2159,Z2159⟩,⟨Z3134,Z6712,Z3134,Z3134⟩⟩,⟨⟨Z736,Z4497,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5224,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R Z5964 u74 74),Z2315,Z2315⟩,⟨Z3335,(R Z7033 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z1017,Z4816,Z1017,Z1017⟩,⟨(R u35 Z1822 35),Z5339,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2474 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3508,(R Z7208 u74 74),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3591,(R (R Z7268 u74 74) u119 119),Z161⟩,⟨Z1133,Z4888,Z1133,Z1133⟩,⟨(R (R Z1897 u5 5) u33 33),Z5390,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u52 Z2648 52),Z6268,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z347,Z3810,Z7528,Z347⟩,⟨(R (R Z1305 u81 81) u121 121),Z5038,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u48 Z2041 48),Z5583,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R Z6478 u21 21) u85 85) u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z560,Z4105,(R Z7799 u119 119),Z560⟩,⟨(R u96 Z1444 96),Z5142,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,Z5792,Z2208,Z2208⟩,⟨Z3191,(R Z6783 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4673,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5258,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6038,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R (R Z7078 u77 77) u119 119),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3644,(R (R Z7335 u21 21) u85 85),(R Z191 u66 66)⟩,⟨Z1166,Z4920,Z1166,Z1166⟩,⟨Z1937,Z5417,Z1937,Z1937⟩,⟨Z2754,(R Z6330 u77 77),Z2754,Z2754⟩⟩,⟨⟨Z377,Z3854,(R (R Z7635 u21 21) u85 85),Z377⟩,⟨Z1338,Z5064,Z1338,Z1338⟩,⟨Z2083,Z5679,Z2083,Z2083⟩,⟨(R u115 Z3042 115),Z6560,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z613 u74 74),Z4221,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1505,Z5167,Z1505,Z1505⟩,⟨(R u48 Z2243 48),Z5832,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3249,Z6832,Z3249,Z3249⟩⟩,⟨⟨Z920,Z4744,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5284,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),(R Z6102 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,(R (R Z7113 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z277,Z3701,(R (R (R Z7399 u21 21) u77 77) u85 85),Z277⟩,⟨(R u32 Z1203 32),Z4946,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,Z5505,Z1963,Z1963⟩,⟨Z2791,(R (R Z6403 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R (R (R Z7663 u21 21) u85 85) u119 119),(R u65 Z447 65)⟩,⟨Z1376,Z5083,Z1376,Z1376⟩,⟨Z2139,Z5720,Z2139,Z2139⟩,⟨(R Z3104 u116 116),Z6648,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z679,Z4353,Z679,Z679⟩,⟨(R u32 Z1535 32),Z5189,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z5862,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3319,(R (R Z6971 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u115 Z982 115),Z4774,(R u115 Z982 115),(R u115 Z982 115)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5308,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2435 112),Z6150,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z310,Z3761,(R (R Z7484 u77 77) u119 119),Z310⟩,⟨(R u96 Z1242 96),Z5001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1993,Z5550,Z1993,Z1993⟩,⟨(R Z2892 u116 116),(R (R Z6451 u21 21) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z531,Z4017,(R (R Z7685 u21 21) u85 85),Z531⟩,⟨Z1405,Z5114,Z1405,Z1405⟩,⟨Z2167,Z5759,Z2167,Z2167⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6736 u21 21) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z740,Z4557,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5229,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R (R Z5982 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3351,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z1027,Z4839,Z1027,Z1027⟩,⟨(R u52 Z1834 52),Z5359,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u112 Z2478 112),(R Z6194 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3533,(R Z7217 u74 74),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38866 ok38866)
