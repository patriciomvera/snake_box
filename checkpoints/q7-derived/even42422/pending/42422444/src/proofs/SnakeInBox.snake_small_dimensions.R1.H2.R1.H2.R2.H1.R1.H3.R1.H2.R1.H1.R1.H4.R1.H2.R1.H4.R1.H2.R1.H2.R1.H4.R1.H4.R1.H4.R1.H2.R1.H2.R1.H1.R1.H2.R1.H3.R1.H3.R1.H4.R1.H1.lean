import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s42786 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 9002902928456405270596) (lf 1106053)) (node (lf 127005875298439) (lf 7379454321087469649950) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 882794047180668942) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827033) (lf 7305658327697637818380) (lf 1827033) (lf 1827033))) (node (node (lf 86321394720907) (lf 3309923) (lf 86321394720907) (lf 86321394720907)) (node (lf 96768768655502) (lf 8855401018067335692328) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858300559) (lf 1107974029354909722) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056427) (lf 7231871352502177021966) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252833928) (lf 7600761199080276983824) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9371873829932193398836) (lf 12416622761) (lf 12416622761)) (node (lf 16443416787) (lf 137452510781514) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511223) (lf 137452107366422) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 7379481339386699038744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 9372063002007264231514) (lf 1515681) (lf 1515681)) (node (lf 138003542139035) (lf 9002749773083725561864) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578889951) (lf 9076897047244492931098) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 8560235114981610897478) (lf 13221798021)) (node (lf 89464347826477860678565896) (lf 7600878300367170224158) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181424653697099) (lf 1107974028549603342) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925349) (lf 8560181039900245147660) (lf 1925349) (lf 1925349))) (node (node (lf 7527046280383705464964) (lf 3506545) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 7896107278036934131756) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 1157540563961659428) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063197843628) (lf 7748542316153569624078) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 116560313385092) (lf 8043555114444149587984) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094124061) (lf 9371909859828724056118) (lf 4094124061) (lf 4094124061)) (node (lf 47834326425623) (lf 141304023400566) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 1099005860212703254) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 86441664369572614550798350) (lf 8043744270026546003992) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 738678858701897736) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 1126008767621152776) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 9076680879959936892964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3260743) (lf 1126034060818153546) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 9371873817837565493278) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535388921925) (lf 115454224113686) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 1126034056657403916) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443187381) (lf 7600896323561772761134) (lf 16443187381) (lf 16443187381)) (node (lf 8855378520966094717072) (lf 1157552658723962918) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986913395) (lf 747682203089190934) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252200188107210760) (lf 9371864802941729341456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091037) (lf 9150512912042392404040) (lf 16980091037) (lf 16980091037)) (node (lf 1108007568621101254) (lf 7231763262812585050120) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812229816) (lf 7305658335394219212826) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1107974028146950152) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832803997) (lf 7748272099076415275020) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 1126015366570065956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379454317793767399556) (lf 3424599) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915460010125) (lf 9297942731852075089960) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 747686059164614682) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 7305604285601620901902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 1144026468625399884) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292327) (lf 9150539919346505515054) (lf 12819292327) (lf 12819292327)) (node (lf 119861130453186) (lf 1157536168196784198) (lf 119861130453186) (lf 119861130453186)) (node (lf 13724936101522781667380) (lf 1107975676205760534) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 120407194837147) (lf 6862900447727854010392) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325151) (lf 8855401038958056620110) (lf 17114325151) (lf 17114325151)) (node (lf 14564368585) (lf 1107960283042856968) (lf 14564368585) (lf 14564368585)) (node (lf 1135045110511911098) (lf 8560181047596826542106) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1026919682631049348) (lf 9371846795140289593372) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 945844441829752844) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587355) (lf 6125012663782550487052) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 1126008769634418726) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1126010970670972996) (lf 1597575)) (node (lf 1035927981128999046) (lf 7527046288075924013086) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119310502109321) (lf 909815644944941070) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810649) (lf 9002758782482003574796) (lf 1810649) (lf 1810649))) (node (node (lf 112710479093899) (lf 3309929) (lf 112710479093899) (lf 112710479093899)) (node (lf 1450033) (lf 9372026945722454507560) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 137449289293850) (lf 122609439694991) (lf 122609439694991)) (node (lf 15772262573) (lf 8560036925811680657422) (lf 15772262573) (lf 15772262573))) (node (node (lf 10537345157) (lf 7379409277394614468624) (lf 10537345157) (lf 10537345157)) (node (lf 16711622825) (lf 9372062981116543303732) (lf 16711622825) (lf 16711622825)) (node (lf 134705007206597) (lf 1157559258746617938) (lf 134705007206597) (lf 134705007206597)) (node (lf 65428660084791) (lf 1098987168514752534) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 121506572230797) (lf 7527091320773662916632) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 10805583894) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 7748380183268449107976) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105473) (lf 7305658340891777351716) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 9003056051943247773766) (lf 11208351879)) (node (lf 128104447402149) (lf 9371783745845017919518) (lf 128104447402149) (lf 128104447402149)) (node (lf 129206509478091) (lf 90170758299670) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925315) (lf 7748542315054057996300) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3162487) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 9371864818334892130348) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1157560355171254308) (lf 5436416017) (lf 5436416017)) (node (lf 8523751471) (lf 1126010967047094286) (lf 8523751471) (lf 8523751471))) (node (node (lf 3691192343) (lf 7600842263873569800208) (lf 3691192343) (lf 3691192343)) (node (lf 8389107765) (lf 9372062982216054931510) (lf 8389107765) (lf 8389107765)) (node (lf 65426780905495) (lf 6124949611188743929864) (lf 65426780905495) (lf 65426780905495)) (node (lf 1117028512710705334) (lf 137455328985110) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 999903581619609754) (lf 6862900449926877265948) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7822338331541218279556) (lf 882794046778015752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820749) (lf 9002956938666584981512) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 8560181053094384680996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 1126027464285159506) (lf 110512261111943)) (node (lf 163831125229612) (lf 9150566932148176764958) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249052440094493458444) (lf 127554154201110) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781927) (lf 747675606019391502) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482917) (lf 8855337970971087274030) (lf 1482917) (lf 1482917)) (node (lf 5839167571) (lf 891820489163980868) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867123) (lf 945840589646282774) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 972878685320454280) (lf 9372062961325334003728) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 9371900862525073948744) (lf 4228309023) (lf 4228309023)) (node (lf 8120901719) (lf 8559928836122088685576) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140411) (lf 9002758790178584969242) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 160531650773029) (lf 9150359765465805717532) (lf 160531650773029) (lf 160531650773029)) (node (lf 127007083520135) (lf 725157614727577612) (lf 127007083520135) (lf 127007083520135)) (node (lf 1826911) (lf 693631310174011404) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 1126034058268016676) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 846773498580074636) (lf 9150404808059149271080) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 891801247240732698) (lf 14832738445) (lf 14832738445)) (node (lf 136904835899561) (lf 9002704740385986658318) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849055752) (lf 5829855753602429288464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 9150548926545760272430) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 1157552660871446598) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641074869) (lf 909818389160312854) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194820747) (lf 7822131139562495524888) (lf 120407194820747) (lf 120407194820747)) (node (lf 401441) (lf 9150666037728258162766) (lf 401441) (lf 401441)) (node (lf 14564270233) (lf 7231817306008113594376) (lf 14564270233) (lf 14564270233)) (node (lf 1711438235534327868) (lf 7748542322750639390746) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1324087980348211239) (lf 9371864809538799108124) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259986953) (lf 1107974028415385612) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 7748326142271943819276) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 9076707902657212792870) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1122437) (lf 3326251) (lf 1126015368717549636) (lf 1122437)) (node (lf 31338833174565) (lf 7379481342685233922078) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 945833995731091470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1777873) (lf 7453367388276404027404) (lf 1777873) (lf 1777873))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 7600842279266732589100) (lf 3288702993) (lf 3288702993)) (node (lf 936862535504150670) (lf 882795697723179044) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16174915757) (lf 7453367389375915655182) (lf 16174915757) (lf 16174915757))) (node (node (lf 14295670937) (lf 6346436645261274316816) (lf 14295670937) (lf 14295670937)) (node (lf 1414164371881811994) (lf 9150485880549023481910) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 9003002018649834406084) (lf 1099005863232700520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798732086116386258998) (lf 1044946171204288534) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 8117414157133615939724) (lf 7896107267041817853976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 141303619682337) (lf 1663171) (lf 1663171)) (node (lf 120410684874907) (lf 8560172030501967134728) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056881) (lf 9002758795676143108132) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1126035160061362246) (lf 1122313)) (node (lf 128104447402121) (lf 9371846796239801221150) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416439435) (lf 91268122460182) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638241477) (lf 8560235083095773691916) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3277175) (lf 43433863667727) (lf 43433863667727)) (node (lf 1491124) (lf 9372062976718496792620) (lf 1491124) (lf 1491124)) (node (lf 16174948559) (lf 1157532867514368038) (lf 16174948559) (lf 16174948559)) (node (lf 201219084238894) (lf 1126015365093670926) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 47832447000599) (lf 9371765723749927010320) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 7896134307331279798330) (lf 12685107381) (lf 12685107381)) (node (lf 135804250415303) (lf 8559919828922833928200) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 7305649328194964455450) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270367) (lf 7895918118056491204636) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 909815644542287880) (lf 1630279) (lf 1630279)) (node (lf 6241755165) (lf 9076842994153359736840) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 7748542328248197529636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 1126034062831419496) (lf 110511187435657)) (node (lf 1417261) (lf 9372062969021915398174) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 135247849332758) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642313) (lf 945833992576483342) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443187381) (lf 7822347324439237607470) (lf 16443187381) (lf 16443187381)) (node (lf 6107619411) (lf 945863684692525124) (lf 6107619411) (lf 6107619411)) (node (lf 64329148440629) (lf 137449288450070) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 50029859676187) (lf 7379400274593406222360) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 9298276015816687157320) (lf 12819325103) (lf 12819325103)) (node (lf 5973385241) (lf 738665108095549448) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791643) (lf 7453367395972985421850) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 95119098552453) (lf 7895990175650529263644) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 738678858970333196) (lf 127008023044231) (lf 127008023044231)) (node (lf 6376087583) (lf 891789696731103244) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 7748515307749944885286) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 385063) (lf 8855337967672552390696) (lf 385063) (lf 385063)) (node (lf 52232104534087) (lf 945840589646340122) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789159081) (lf 7231862345302922264590) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059465) (lf 7379382255796850196496) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 9150666020136072118318) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 1157560357452955718) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748852) (lf 1107976775717404694) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981871590655615114) (lf 6346436649659320827928) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564849) (lf 9371927890719907987540) (lf 1564849) (lf 1564849)) (node (lf 52232909905947) (lf 8559982879317617229832) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980598973) (lf 1126010967852400666) (lf 16980598973) (lf 16980598973))) (node (node (lf 100617059377319) (lf 9371900838335818137628) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 88520215674894) (lf 114912455614661) (lf 114912455614661)) (node (lf 778333) (lf 1125984578633416716) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 1126015366704283686) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074117765) (lf 3506485) (lf 1126035159927144516) (lf 11074117765)) (node (lf 31338833158153) (lf 9371729702649489375262) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 1044913187533422606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1712289) (lf 9076680866765797359628) (lf 1712289) (lf 1712289))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 7379508371979579588652) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1157536165915082788) (lf 1712209) (lf 1712209)) (node (lf 16980222125) (lf 8560181040999756775438) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295670917) (lf 6715389541134645952528) (lf 14295670917) (lf 14295670917)) (node (lf 16845889723) (lf 9150512902146787754038) (lf 16845889723) (lf 16845889723)) (node (lf 65426915254295) (lf 141304023285864) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775308983) (lf 1044950569250865174) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915343) (lf 9371864807339775852568) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 1157503178686709768) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8191345281055680184474) (lf 7453376393276635529224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 7453367401470543560740) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 1126015369120202826) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 9371864810638310735902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 108862456250390) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876133) (lf 9003056020057410568204) (lf 1876133) (lf 1876133))) (node (node (lf 96216999387275) (lf 3424633) (lf 96216999387275) (lf 96216999387275)) (node (lf 1387172460931514421) (lf 7600878309163263246382) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432081) (lf 1157536166049300518) (lf 14027432081) (lf 14027432081)) (node (lf 16175145169) (lf 9076897040647423164430) (lf 16175145169) (lf 16175145169))) (node (node (lf 1253401) (lf 8043681215233716191248) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 9372026955618059157562) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571270) (lf 639585915353808904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 9002749782979330211866) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319071) (lf 8043537106642709839900) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 1044923633363648520) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353243) (lf 5682236762817187397644) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 1126010968523489316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379382255801213173892) (lf 3293523) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068316686594672459788) (lf 7600842277067709333544) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738507) (lf 16778534934) (lf 14832738507) (lf 14832738507)) (node (lf 1621361844068098120) (lf 137448483110926) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7600842271574514024582) (lf 981891931754414110) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1157559257807093828) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329169461) (lf 909817289648668694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107160603) (lf 8043483061248158040088) (lf 6107160603) (lf 6107160603)) (node (lf 12819292319) (lf 9371927886321861476428) (lf 12819292319) (lf 12819292319)) (node (lf 14564384981) (lf 909801896485765128) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663447770) (lf 9076680874462378754074) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 810742502202318980) (lf 7600896313666168111132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 1157532865769537548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6375989279) (lf 1098955282677153804) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 1126007670122774566) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217805837) (lf 3162467) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 8855364989270316662824) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989319) (lf 1044923634571608090) (lf 6375989319) (lf 6375989319)) (node (lf 8855486620552901755048) (lf 8560027918612425900046) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114910844559497) (lf 6346382602065745772560) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639157) (lf 9372062977818008420398) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 1157552661139882058) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 945863679390810134) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 6715389545532692463640) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9150666042126304673878) (lf 1548465) (lf 1548465)) (node (lf 121510733439179) (lf 7231862342004387381256) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 1126015365898977306) (lf 2089087) (lf 2089087))) (node (node (lf 127005875314855) (lf 9298140883638609985564) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 738678859104550926) (lf 128107132035271) (lf 128107132035271)) (node (lf 729169) (lf 8560027917512914272268) (lf 729169) (lf 729169)) (node (lf 3211559) (lf 1126034058402234406) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1138821) (lf 3408169) (lf 9076689904751377694788) (lf 1138821)) (node (lf 819750800968704134) (lf 8043537107742221467678) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107132035269) (lf 1157532865903755278) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827025) (lf 7453232280287582666764) (lf 1827025) (lf 1827025))) (node (node (lf 95117487743115) (lf 3342691) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465417232526) (lf 9150548923247225389096) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 1157560354500165658) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925323) (lf 7305658328797149446158) (lf 1925323) (lf 1925323))) (node (node (lf 221207) (lf 8855139796094808195088) (lf 221207) (lf 221207)) (node (lf 12416622745) (lf 9371909858729212428340) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771141) (lf 141304023040074) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 909835981346619414) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478164998020239958028) (lf 7600842268271616311320) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 9372063014101892137072) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 1125990075923202056) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061709118619838) (lf 1126034057596928026) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9002956972751445442630) (lf 9597689991)) (node (lf 97318121824421) (lf 8043600158137004769310) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459003467) (lf 137449759162382) (lf 181425459003467) (lf 181425459003467)) (node (lf 1876163) (lf 9002902897670079692812) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582794) (lf 3178869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686313) (lf 9150485875051465343020) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1044925284308811812) (lf 7583965261) (lf 7583965261)) (node (lf 1135035764260307116) (lf 8560199055398266290190) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 116560313417860) (lf 9371720687753653223440) (lf 116560313417860) (lf 116560313417860)) (node (lf 8389107771) (lf 9371927874227233570870) (lf 8389107771) (lf 8389107771)) (node (lf 65426781003799) (lf 5239505895649074839560) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371723990) (lf 1108013059601661974) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 122606218076303) (lf 9372026936926361485336) (lf 122606218076303) (lf 122606218076303)) (node (lf 112713432342661) (lf 1157515273314795528) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241869909) (lf 7748542312855034740744) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 1126007669988556836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 1126035160329797706) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 8043735266125826129950) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51132458688581) (lf 115459526115350) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257863) (lf 1126035156169048076) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058213) (lf 8855274920576303972398) (lf 12685058213) (lf 12685058213)) (node (lf 1728595) (lf 1157559255793827878) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 882790193923571734) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330573028833030774792) (lf 9371873810140984098832) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 9298086864632337252424) (lf 4228341791) (lf 4228341791)) (node (lf 1108007568553951430) (lf 7305550239107557474312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302006923448) (lf 7453232287984164061210) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 29140078370853) (lf 7600833263271384809500) (lf 29140078370853) (lf 29140078370853)) (node (lf 113812943986823) (lf 1157560353292206088) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980353229) (lf 8559928838321111941132) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 9003056033251550101540) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 12684992677) (lf 9371729708147047514152) (lf 12684992677) (lf 12684992677)) (node (lf 14027432077) (lf 1157516374034399258) (lf 14027432077) (lf 14027432077)) (node (lf 132506789404841) (lf 7453178238191565750286) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82209907356971112272592904) (lf 1144046259834699888) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577454263) (lf 9298113871936450363438) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 945864784204152902) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 137449959620630) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102814874558603) (lf 7379409281792660979736) (lf 102814874558603) (lf 102814874558603)) (node (lf 499761) (lf 9150548944137946316878) (lf 499761) (lf 499761)) (node (lf 16711885013) (lf 137448080457736) (lf 16711885013) (lf 16711885013)) (node (lf 1144052309766652090) (lf 9002902905366661087258) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1368103) (lf 7600977378459460927516) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1157540562351046668) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 7748542329347709157414) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3195179) (lf 8560235113882099269700) (lf 1597579)) (node (lf 1035927981531652230) (lf 7600833264370896437278) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 1157536164438687758) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810641) (lf 9076545758776975998988) (lf 1810641) (lf 1810641))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 9298275998224501112872) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 141304022646810) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175112365) (lf 9002758783581515202574) (lf 16175112365) (lf 16175112365))) (node (node (lf 12147990681) (lf 7526983229984559317008) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 9371783759039157452854) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 1108000967859552338) (lf 14832804037) (lf 14832804037)) (node (lf 69826975031351) (lf 1107994367903711254) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861581) (lf 7600878297068635340824) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 141300532297761) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122610245001371) (lf 8560036922513145774088) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056895) (lf 7453232293481722200100) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 9076843028238220197958) (lf 13355835527)) (node (lf 97318121824393) (lf 7600959365160463040542) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455051) (lf 141298250317846) (lf 113813212455051) (lf 113813212455051)) (node (lf 128658297356482) (lf 8560199054298754662412) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 25840603766799) (lf 3211639) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 8855364991469339918380) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 137449960644644) (lf 7583965201) (lf 7583965201)) (node (lf 7583948847) (lf 8560235084195285319694) (lf 7583948847) (lf 7583948847))) (node (node (lf 5838675991) (lf 7895990169053459496976) (lf 5838675991) (lf 5838675991)) (node (lf 4094009373) (lf 9372080996614564446262) (lf 4094009373) (lf 4094009373)) (node (lf 103367511432038939215151126) (lf 7231754255613330292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050110474928310) (lf 137455463219222) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8191210140627843104910) (lf 7379409283991684235292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1157532865501102088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369941) (lf 9076743914961557405704) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 9002902910864219226148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499205) (lf 3195211) (lf 9076897078030818508882) (lf 110510650499205)) (node (lf 19998818348) (lf 9298140884738121613342) (lf 19998818348) (lf 19998818348)) (node (lf 12249052440094493409292) (lf 141302814277654) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15503777959) (lf 882783596853772302) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955783) (lf 3441021) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443154597) (lf 9150485876150976970798) (lf 16443154597) (lf 16443154597)) (node (lf 6107603027) (lf 1157533969039278148) (lf 6107603027) (lf 6107603027)) (node (lf 66528306159701) (lf 1044919782924828694) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 8855401035659521736776) (lf 4228243487) (lf 4228243487)) (node (lf 5973401625) (lf 9076437670186895654920) (lf 5973401625) (lf 5973401625)) (node (lf 139105067163867) (lf 9076545766473557393434) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 160532187643941) (lf 9371720694350722990108) (lf 160532187643941) (lf 160532187643941)) (node (lf 127008023109831) (lf 88520081457164) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376087639) (lf 738667307118805004) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 1126035157779660836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 9371765736944066543656) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 1157533966220705818) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 9076491716680959082510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 6198790635077291409424) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 9371909855430677545006) (lf 3825655833) (lf 3825655833)) (node (lf 12544200349672429731908) (lf 1098987171535028294) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664461525) (lf 945847186716147734) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120409073901723) (lf 8043492068447412797464) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 9372026966613175435342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711884953) (lf 7305604282303086018568) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025498824769596) (lf 8560199061995336056858) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 161631296618535) (lf 7896134290838605381660) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 1157560353560641548) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587343) (lf 8559982881516640485388) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 1126010968657707046) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 11074084997) (lf 3457325) (lf 9003056050843736145988) (lf 11074084997)) (node (lf 22542605918217) (lf 7600842271570151194654) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1157540562485264398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105561) (lf 7748515293456293724172) (lf 2105561) (lf 2105561))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 7895990184446622285868) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728590) (lf 1157532867380150308) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980418765) (lf 7748515294555805351950) (lf 16980418765) (lf 16980418765))) (node (node (lf 12147990661) (lf 6420223621556246741008) (lf 12147990661) (lf 12147990661)) (node (lf 12685107355) (lf 9371846809433940754486) (lf 12685107355) (lf 12685107355)) (node (lf 1761367) (lf 1157559260223012968) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 1098989367538040854) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 8043681219631762702360) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 725156514947497992) (lf 1728707) (lf 1728707)) (node (lf 138003407855771) (lf 9002893888271801679880) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 9076545771971115532324) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 8560235117180634153034) (lf 22541666230281)) (node (lf 97318121808009) (lf 7600977379558972555294) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314768011) (lf 141298384551958) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638241445) (lf 9002956940865608237068) (lf 15638241445) (lf 15638241445))) (node (node (lf 1215997190170869775) (lf 3309943) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1523892) (lf 7600869301964008489006) (lf 1523892) (lf 1523892)) (node (lf 14027448465) (lf 891803996489564198) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 9003056021156922195982) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 7527109330774125920272) (lf 3691241495) (lf 3691241495)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 122609976631495) (lf 9002641686692668473352) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393785) (lf 7453223280784909303834) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270365) (lf 8043492070646436053020) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 1157536164036034568) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369885) (lf 1126034056388968456) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 8560199067492894195748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261177481) (lf 3391821) (lf 1126035162343063656) (lf 110512261177481)) (node (lf 3288703013) (lf 6715398561528040243240) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849541) (lf 135250735710230) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642281) (lf 1044913185855029262) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058213) (lf 7896134300734210031662) (lf 12685058213) (lf 12685058213)) (node (lf 7718232147) (lf 1157540566109143108) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 747687700647411734) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 7526974227183351070744) (lf 6107144219) (lf 6107144219)) (node (lf 12819325087) (lf 9372062992111659581512) (lf 12819325087) (lf 12819325087)) (node (lf 8120901705) (lf 747672307484508168) (lf 8120901705) (lf 8120901705)) (node (lf 140204578791611) (lf 7748515301152875118618) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 99517145063557) (lf 8855220867485170778140) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489772093634) (lf 1157515273583230988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376054863) (lf 909804095509020684) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 8560172046994641551398) (lf 3424537) (lf 3424537)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243471) (lf 9298059825442386935848) (lf 4228243471) (lf 4228243471)) (node (lf 5302214727) (lf 945844442769276954) (lf 5302214727) (lf 5302214727)) (node (lf 136904835670185) (lf 7305649321597894688782) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559503) (lf 7526956208386795044880) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825541145) (lf 9298239972726016966702) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 141304023007302) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982617780) (lf 137450093854742) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 981886983952629915) (lf 6420223625954293252120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 9150666041026793046100) (lf 1564833) (lf 1564833)) (node (lf 50033349713947) (lf 9002704737087451774984) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980549853) (lf 8560235090792355086362) (lf 16980549853) (lf 16980549853))) (node (node (lf 96218610196615) (lf 9371909845535072895004) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125765) (lf 141296773808142) (lf 119310502125765) (lf 119310502125765)) (node (lf 778329) (lf 6125057699778824273932) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 9003056034351061729318) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221601413) (lf 3473723) (lf 7748542346939895201862) (lf 13221601413)) (node (lf 57728185999397) (lf 8043591150937750011934) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 1157552657113350158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9445732885817342951584) (lf 1126007668377944076) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9371765739143089799212) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 945846087204503585) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063198040268) (lf 9002902898769591320590) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 98966516727940) (lf 6862963493724590800912) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845856923) (lf 9371873831031705026614) (lf 16845856923) (lf 16845856923)) (node (lf 52232641470535) (lf 1157560360539963508) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310323415) (lf 1098993765584617494) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 34636696838159) (lf 8855364980474223640600) (lf 34636696838159) (lf 34636696838159)) (node (lf 178125984563269) (lf 88519813021704) (lf 178125984563269) (lf 178125984563269)) (node (lf 9224371956933029675162) (lf 7748524298456525225992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 7748515306650433257508) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989886728896521) (lf 3162439) (lf 9003056054142271029322) (lf 1188989886728896521)) (node (lf 8560118009301034123428) (lf 7896134291938117009438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058123378647646346) (lf 141300532297750) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443547845) (lf 9076842996352382992396) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3449251) (lf 113809185431691) (lf 113809185431691)) (node (lf 11363716799950966136868) (lf 7896026214343152943150) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 945847192018108454) (lf 16174948553) (lf 16174948553)) (node (lf 16175145137) (lf 1126034056791621646) (lf 16175145137) (lf 16175145137))) (node (node (lf 31337759301641) (lf 9371846788543219826704) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 9372062984415078187066) (lf 12685058205) (lf 12685058205)) (node (lf 999917878962176198) (lf 5682236760618164142088) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905775554793) (lf 9076536759274302636058) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319069) (lf 6420241642551826022428) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 1157552656710696968) (lf 179226167279687) (lf 179226167279687)) (node (lf 14832853149) (lf 6124958620587021942796) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 8560235096289913225252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 7895990182247599030312) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 17249026070) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621361844068098088) (lf 6051225688587089690638) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1187857) (lf 927848737299611694) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9298086850338686091310) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380739748034) (lf 1157560357318737988) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13724936103172250681428) (lf 945846087204503574) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 50031738740763) (lf 6198817661073102192664) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 9372026965513663807564) (lf 17114325175) (lf 17114325175)) (node (lf 14564384969) (lf 945830694041600008) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663447738) (lf 1126007669317468186) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1026919682631073957) (lf 8043618171436002656284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489704943750) (lf 891801246301208588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523603999) (lf 1107962482066112524) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 7453376409769309945894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1206988891270283277) (lf 3195235) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 105015105872015) (lf 9150512894450206359592) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302181903) (lf 1157552657918656538) (lf 5302181903) (lf 5302181903)) (node (lf 9150634525732254580904) (lf 9002749776382260445198) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674566190327676371080) (lf 6420169578360718196752) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 14832804051) (lf 1157559258209747018) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511283) (lf 1044942872669356054) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 51129237069837) (lf 7379472332187444281368) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 9372026971011221946454) (lf 1548449) (lf 1548449)) (node (lf 138003542139091) (lf 7305649318299359805448) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523800671) (lf 9003056027753991962650) (lf 8523800671) (lf 8523800671))) (node (node (lf 127004935774343) (lf 9371927859933582409756) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614601) (lf 1157515273717448718) (lf 114912455614601) (lf 114912455614601)) (node (lf 663585) (lf 9002749775282748817420) (lf 663585) (lf 663585)) (node (lf 3227943) (lf 1126035157913878566) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1597573) (lf 3424553) (lf 1126008771647684676) (lf 1597573)) (node (lf 1035927981531660455) (lf 9150341752166807830558) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455598217) (lf 891801246435426318) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105567) (lf 7748380185467472363532) (lf 2105567) (lf 2105567))) (node (node (lf 112709673787531) (lf 3178857) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780697969049742) (lf 9371909852132142661672) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 137449288507418) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846250187) (lf 7453232281387094294542) (lf 16846250187) (lf 16846250187))) (node (node (lf 679959) (lf 9371648630159615164432) (lf 679959) (lf 679959)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 14564368581) (lf 1044950573076250706) (lf 14564368581) (lf 14564368581)) (node (lf 69826975260759) (lf 945864778902454294) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10537361549) (lf 7895990173451506008088) (lf 10537361549) (lf 10537361549)) (node (lf 1450145) (lf 9372081028500401651824) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 7231871349203642138632) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118423230) (lf 1126035157108572186) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 9076743949046417866822) (lf 11208302727)) (node (lf 101716168335525) (lf 9371765731446508404766) (lf 101716168335525) (lf 101716168335525)) (node (lf 181425459019851) (lf 141304022548494) (lf 181425459019851) (lf 181425459019851)) (node (lf 1925351) (lf 9076689873965052117004) (lf 1925351) (lf 1925351))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 9371846803936382615596) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1157552658589745188) (lf 5436448785) (lf 5436448785)) (node (lf 1135039062795190444) (lf 9002920913168100835342) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 954862087519273092) (lf 7379481334988652527632) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4094074925) (lf 9150666024534118629430) (lf 4094074925) (lf 4094074925)) (node (lf 52232641372183) (lf 630578716099051528) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144050661371723958) (lf 137454523580438) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 855771900802187406) (lf 9372062965723380514840) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111478853765) (lf 747686057956655112) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241869901) (lf 1126010966644441096) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 7453376408669798318116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 9003056058540317540434) (lf 92919001325703)) (node (lf 3959808045) (lf 8043744273325080887326) (lf 3959808045) (lf 3959808045)) (node (lf 42336231399437) (lf 115457378631702) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 693632409685639182) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 3375485) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548469) (lf 9371783754641110941742) (lf 1548469) (lf 1548469)) (node (lf 50033618231379) (lf 1157560355305472038) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 891797393312530454) (lf 7986896979) (lf 7986896979))) (node (node (lf 12416393353) (lf 9371900831738748370960) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 9371873840927309676616) (lf 8523341883) (lf 8523341883)) (node (lf 5973401685) (lf 7453124191697502322696) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 7748380193164053757978) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315079681447624741) (lf 7895981168451274506268) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023060679) (lf 137449759113224) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832738461) (lf 9076437672385918910476) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 1126027461198151716) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 11611185293) (lf 7379517376979811090472) (lf 11611185293) (lf 11611185293)) (node (lf 14832738501) (lf 882794047985975322) (lf 14832738501) (lf 14832738501)) (node (lf 136904835915977) (lf 7748326143371455447054) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 82209907429036952849072140) (lf 1144050657881211000) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 9371900848231422787630) (lf 16577388711) (lf 16577388711)) (node (lf 64327135158341) (lf 1157540566243360838) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 882796790993436694) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407060603019) (lf 7526983234382605828120) (lf 120407060603019) (lf 120407060603019)) (node (lf 499745) (lf 9371909873022863589454) (lf 499745) (lf 499745)) (node (lf 14564368537) (lf 6051225685288554807304) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9076689881661633511450) (lf 2072701) (lf 2072701))) (node (node (lf 30239724216359) (lf 8043699236229295472668) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1157552656979132428) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 7305604284502109274124) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 8560199068592405823526) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 106661890015364) (lf 3244331) (lf 9002956971651933814852) (lf 106661890015364)) (node (lf 1384489) (lf 8043555122140730982430) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 945833992576573454) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105565) (lf 1125991175703281676) (lf 2105565) (lf 2105565))) (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 9372062974519473537064) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728646) (lf 747687708901818404) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16980517069) (lf 9076545759876487626766) (lf 16980517069) (lf 16980517069))) (node (node (lf 14295474329) (lf 7895918111459421437968) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 7896107283534492270646) (lf 1531963) (lf 1531963)) (node (lf 16443482325) (lf 1157560358258262098) (lf 16443482325) (lf 16443482325)) (node (lf 13798732086666477846582) (lf 137452241600534) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 14832345229) (lf 9371765728147973521432) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 141300800765985) (lf 1614019) (lf 1614019)) (node (lf 138003676356763) (lf 1125991175434846216) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056893) (lf 7748380198661611896868) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 9076897071433748742214) (lf 13356032135)) (node (lf 128104984289447) (lf 7896107270340352737310) (lf 128104984289447) (lf 128104984289447)) (node (lf 129207314784459) (lf 91262015512598) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908965) (lf 9076707888363561631756) (lf 1908965) (lf 1908965))) (node (node (lf 43432789811215) (lf 3228023) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 9371873825534146887724) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 141304022728740) (lf 14027448525) (lf 14027448525)) (node (lf 8523472943) (lf 9002956941965119864846) (lf 8523472943) (lf 8523472943))) (node (node (lf 30238650343447) (lf 8855220860888101011472) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 8043699252721969889338) (lf 8389107757) (lf 8389107757)) (node (lf 119311441748167) (lf 7305541231908302716936) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 6125057707475405668378) (lf 2039929) (lf 2039929))) (node (node (lf 999903581619609742) (lf 7526983236581629083676) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8412670170696942895236) (lf 891801246032773128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820701) (lf 1126015364691017736) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9076689887159191650340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111941) (lf 3244363) (lf 1126034061355024466) (lf 110512261111941)) (node (lf 19998916652) (lf 9371927861033094037534) (lf 19998916652) (lf 19998916652)) (node (lf 114912724082885) (lf 134151224066070) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108013067185733798) (lf 891790796242731022) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 113811198697607) (lf 3473789) (lf 113811198697607) (lf 113811198697607)) (node (lf 2007221) (lf 9371846805035894243374) (lf 2007221) (lf 2007221)) (node (lf 7718215763) (lf 909834887673495620) (lf 7718215763) (lf 7718215763)) (node (lf 66528306159669) (lf 1098962979258581014) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080612379) (lf 6198808653873847435288) (lf 2080612379) (lf 2080612379)) (node (lf 8523341855) (lf 9150548940839411433544) (lf 8523341855) (lf 8523341855)) (node (lf 5973385289) (lf 1125977981295116296) (lf 5973385289) (lf 5973385289)) (node (lf 139105067163835) (lf 1125991176642805786) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 160532187676709) (lf 7527055294175667142684) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393151111) (lf 725164211797442572) (lf 118211393151111) (lf 118211393151111)) (node (lf 6376087631) (lf 747674506507763724) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 7305793449980110340134) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (node (lf 3288719399) (lf 7600959370658021179432) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 909815645750247450) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 1125984578767634446) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 97316511015053) (lf 6346364587667236257808) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639543) (lf 8855419035764380090414) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230546) (lf 1157559257941311558) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664330421) (lf 1044926379994693654) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073868939) (lf 8855148807692109463576) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564861) (lf 9372062995410194464846) (lf 1564861) (lf 1564861)) (node (lf 1794139) (lf 7453178234893030866952) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 9002920919765170602010) (lf 16980599029) (lf 16980599029))) (node (node (lf 161631833489447) (lf 8043708243428550230044) (lf 161631833489447) (lf 161631833489447)) (node (lf 99135754527527676485877828) (lf 137449759145996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14966972575) (lf 9002704739286475030540) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 8560235097389424853030) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 13221568645) (lf 3391797) (lf 1126027463345635396) (lf 13221568645)) (node (lf 57727112241189) (lf 8043564129339985739806) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1044913185855119374) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1777825) (lf 8560172032700990390284) (lf 1777825) (lf 1777825))) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 8855220876281263800364) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 1157533966891794468) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980418733) (lf 1126007668512161806) (lf 16980418733) (lf 16980418733))) (node (node (lf 14295474309) (lf 7379454313390888255504) (lf 14295474309) (lf 14295474309)) (node (lf 16845873339) (lf 9371864823832450269238) (lf 16845873339) (lf 16845873339)) (node (lf 48934106587159) (lf 1108013062487457896) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204444672183) (lf 1107996566926999574) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 17044242358287) (lf 9371846792941266337816) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 1157502079175065608) (lf 1613893) (lf 1613893)) (node (lf 138003407790235) (lf 9076680864566774104072) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105597) (lf 1125991177313894436) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 9002956974950468698186) (lf 40133852274697)) (node (lf 128104447385737) (lf 7896125284738862252062) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456770) (lf 107762944606230) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007269) (lf 9076743917160580661260) (lf 2007269) (lf 2007269))) (node (node (lf 1216014783430656015) (lf 3342711) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1523894) (lf 7822230230848925761582) (lf 1523894) (lf 1523894)) (node (lf 14027432137) (lf 1157533967026012198) (lf 14027432137) (lf 14027432137)) (node (lf 7584161841) (lf 9076842997451894620174) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838725143) (lf 7527172381168909221904) (lf 5838725143) (lf 5838725143)) (node (lf 12685107357) (lf 9298140900131284402234) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068499) (lf 9076428662987640897544) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 7748371185964799000602) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270361) (lf 9371657643955939688476) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 945844441561317384) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853205) (lf 1126035155900612616) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 9002920925262728740900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261243017) (lf 3457357) (lf 1126035163148370036) (lf 110512261243017)) (node (lf 4094009381) (lf 7379481348182792060968) (lf 4094009381) (lf 4094009381)) (node (lf 13758980293) (lf 135248588226582) (lf 13758980293) (lf 13758980293)) (node (lf 62129453998121) (lf 1098956382188781582) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174410) (lf 3383707) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443220149) (lf 8043708253324154880046) (lf 16443220149) (lf 16443220149)) (node (lf 7718264915) (lf 1044942876494856260) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867061) (lf 882795691481792534) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 7600761203478323494936) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 9371873843126332932172) (lf 17114325179) (lf 17114325179)) (node (lf 5973286937) (lf 882780298318888968) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 8560172040397571784730) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 99517413499013) (lf 9371729701549977747484) (lf 99517413499013) (lf 99517413499013)) (node (lf 7896134315035445444742) (lf 747686058225090572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523604055) (lf 945832893064855564) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 9002893904764476096550) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 385039) (lf 9371846801737359360040) (lf 385039) (lf 385039)) (node (lf 43435743043599) (lf 945840592800858138) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063176) (lf 7453223274187839537166) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 97316510998665) (lf 7895891089861657165840) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9372026949020989390894) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 1157540566511796298) (lf 14564368595) (lf 14564368595)) (node (lf 1117027413064843444) (lf 891820483057057814) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 981886983818403978) (lf 7379454317788934766616) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105535) (lf 9372026969911710318676) (lf 2105535) (lf 2105535)) (node (lf 104575551798932480008470554) (lf 9076491713382424199176) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980549821) (lf 9002956948562189631514) (lf 16980549821) (lf 16980549821))) (node (node (lf 127005338443943) (lf 8855419025868775440412) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 725164211931660302) (lf 128106595147973) (lf 128106595147973)) (node (lf 761945) (lf 7305649320498383061004) (lf 761945) (lf 761945)) (node (lf 3326245) (lf 9076843010646034153510) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1351813) (lf 3506491) (lf 8560199086184591867974) (lf 1351813)) (node (lf 57727112224777) (lf 7379517371482252951582) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1098966829294845966) (lf 1663051) (lf 1663051)) (node (lf 2900082) (lf 7453376395475658784780) (lf 2900082) (lf 2900082))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 7527109346167288709164) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 945846092506480676) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063198040236) (lf 9076689875064563744782) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 116558702772356) (lf 7379472327789397770256) (lf 116558702772356) (lf 116558702772356)) (node (lf 1126004373065261210) (lf 9371900852629469298742) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232641470487) (lf 141304023384180) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310323383) (lf 1108000964973576214) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 52228882882575) (lf 9371873814539030609944) (lf 52228882882575) (lf 52228882882575)) (node (lf 178126521434181) (lf 725164211529007112) (lf 178126521434181) (lf 178126521434181)) (node (lf 9224371956933029609626) (lf 8560181037701221892104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 8560172045895129923620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989886728962057) (lf 3211591) (lf 1126027463748288586) (lf 1188989886728962057)) (node (lf 8560081976655523119240) (lf 8043708244528061857822) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058124478159274122) (lf 111061479538710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547813) (lf 1126027459587538956) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416622757) (lf 9150404811357684154414) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 1157540564095877158) (lf 14027399313) (lf 14027399313)) (node (lf 16174948529) (lf 1126035156303265806) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330573015638421454856) (lf 7600977371862391160848) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16980091061) (lf 9371864833728054919240) (lf 16980091061) (lf 16980091061)) (node (lf 1108007568621101266) (lf 6051171642093026263048) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641238713) (lf 1125990077131161626) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319065) (lf 6862963500321660567580) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 1098966828892192776) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832804045) (lf 7231763265011608305676) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 9002956954059747770404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454317793297612932) (lf 3424597) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 8855220874082240544808) (lf 11879686309) (lf 11879686309)) (node (lf 13758980237) (lf 738678859909857306) (lf 13758980237) (lf 13758980237)) (node (lf 1621357445551554600) (lf 6125012664882062114830) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9346855575561) (lf 1144021519950659638) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 9371873826633658515502) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 141304022990916) (lf 117661972979906) (lf 117661972979906)) (node (lf 13724936103172250681396) (lf 1044925280483049494) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107389979) (lf 6346391613663047041048) (lf 6107389979) (lf 6107389979)) (node (lf 12819226783) (lf 9372062994310682837068) (lf 12819226783) (lf 12819226783)) (node (lf 16711885015) (lf 1044909887320145928) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 7453376403172240179226) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1026915284316102788) (lf 9371783744745506291740) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 1157533965281181708) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 137448348893196) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 7748524314949199642662) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1207006484530069517) (lf 3228003) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 855780697969049742) (lf 9371873823335123632168) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6375989263) (lf 1098966830100152346) (lf 6375989263) (lf 6375989263)) (node (lf 9150666052579047833768) (lf 9076536752677232869390) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7674638256168252850316) (lf 7379400270195359711248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9371846808334429126708) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319301) (lf 1107996569813041226) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440377431) (lf 1098986069003108374) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10478020867438799962124) (lf 7527046284777389129752) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 2105533) (lf 9372062999808240975958) (lf 2105533) (lf 2105533)) (node (lf 121510733439131) (lf 7453223270889304653832) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800639) (lf 9076843004048964386842) (lf 8523800639) (lf 8523800639))) (node (node (lf 100617059360903) (lf 9372026939125384740892) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 747686058359308302) (lf 128107668906183) (lf 128107668906183)) (node (lf 106390194915959185433296928) (lf 1125990076191637516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260711) (lf 7453376426261984362564) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1138823) (lf 3457321) (lf 7748542345840383574084) (lf 1138823)) (node (lf 1035923583082487942) (lf 6862963501421172195358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107668906181) (lf 1157533965415399438) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 8560036924712169029644) (lf 1826977) (lf 1826977))) (node (node (lf 95118293049483) (lf 3211625) (lf 95118293049483) (lf 95118293049483)) (node (lf 104465350049934) (lf 9150666016837537234984) (lf 104465350049934) (lf 104465350049934)) (node (lf 113813078204559) (lf 137449759260698) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175161517) (lf 7748380186566983991310) (lf 16175161517) (lf 16175161517))) (node (node (lf 679963) (lf 6346391609265000529936) (lf 679963) (lf 679963)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 16443449557) (lf 1157552661676752978) (lf 16443449557) (lf 16443449557)) (node (lf 69826975260727) (lf 1044943972181000214) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832345243) (lf 7379517368183718068248) (lf 14832345243) (lf 14832345243)) (node (lf 2105521) (lf 88520082333708) (lf 2105521) (lf 2105521)) (node (lf 122610245066907) (lf 7453232278088559411208) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708849987774) (lf 7231871364596804927524) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 1126015368851767366) (lf 13355786375)) (node (lf 92919941079177) (lf 8043618172535514284062) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 88521021014038) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892547) (lf 1126008767889588236) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980976582788) (lf 3309941) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 7600977387255553949740) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 1157559255659610148) (lf 7583965257) (lf 7583965257)) (node (lf 8523751503) (lf 9076707889463073259534) (lf 8523751503) (lf 8523751503))) (node (node (lf 2080579607) (lf 7527055287578597376016) (lf 2080579607) (lf 2080579607)) (node (lf 4094074909) (lf 9372026953419035902006) (lf 4094074909) (lf 4094074909)) (node (lf 65427317907479) (lf 5682227753418909384712) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371592886) (lf 1108019656671526934) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 999887088878043278) (lf 6346391615862070296604) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8412670172896167502018) (lf 1157516372826439688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369947) (lf 8560235080896750436360) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 7748524313849688014884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187370119) (lf 3408201) (lf 9076843034835289964626) (lf 110511187370119)) (node (lf 163831125229612) (lf 8855419026968287068190) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249052440094493458500) (lf 141301337702422) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577781959) (lf 738668406630432782) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198697611) (lf 3391869) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443220149) (lf 7600959373956556062766) (lf 16443220149) (lf 16443220149)) (node (lf 63227757764691) (lf 141304022745126) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007157) (lf 909811792090447894) (lf 2007157) (lf 2007157))) (node (node (lf 14563877001) (lf 9372026932528314974224) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 7748272096877392019464) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140443) (lf 8560036932408750424090) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1315079681447624741) (lf 8043555121041219354652) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 141304022499336) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980353181) (lf 1125977981563551756) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 9076897052742051069988) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624254603) (lf 3539291) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 8855256902879259574312) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 1157532866709061658) (lf 13758931085) (lf 13758931085)) (node (lf 128108608430249) (lf 8559982882616152113166) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82209907429036952849072136) (lf 5756068777307456864272) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 8855401021365870575662) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327403610181) (lf 1044943976006484038) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641205941) (lf 891803990382395414) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073885339) (lf 7600770210677578252312) (lf 120409073885339) (lf 120409073885339)) (node (lf 466993) (lf 9371927887421373104206) (lf 466993) (lf 466993)) (node (lf 16711885001) (lf 6125012661583527231496) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 1126008768829112346) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1324087980348211239) (lf 8855355975473992138780) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964745) (lf 1157559254048997388) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587351) (lf 7453178237092054122508) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 9002920926362240368678) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 9463472261) (lf 3309867) (lf 9076743947946906239044) (lf 9463472261)) (node (lf 26940786663461) (lf 6715398556030482104350) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 945844441963970574) (lf 128107668906121) (lf 128107668906121)) (node (lf 1810593) (lf 7305793435686459179020) (lf 1810593) (lf 1810593))) (node (node (lf 95117487743109) (lf 3244399) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703017) (lf 7527055302971760164908) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 1157516374705487908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517037) (lf 1125991175837499406) (lf 16980517037) (lf 16980517037))) (node (node (lf 12147957893) (lf 8043492064049366286352) (lf 12147957893) (lf 12147957893)) (node (lf 4228341787) (lf 8855337975369133785142) (lf 4228341787) (lf 4228341787)) (node (lf 16443416773) (lf 141304023105618) (lf 16443416773) (lf 16443416773)) (node (lf 13798705064518622036022) (lf 945866977925742614) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14832607389) (lf 7379535382582227583000) (lf 14832607389) (lf 14832607389)) (node (lf 1630403) (lf 141302814277665) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 7748515291257270468616) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056889) (lf 8560036937906308562980) (lf 1056889) (lf 1056889)))) (node (node (node (lf 891803995215036551) (lf 3178821) (lf 1126034060549718086) (lf 891803995215036551)) (node (lf 101716168335497) (lf 8043681222930297585694) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410282221707) (lf 91270269943830) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443580645) (lf 1126010966912876556) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550856885) (lf 9372026947921477763116) (lf 12550856885) (lf 12550856885)) (node (lf 14027448521) (lf 882796797234806822) (lf 14027448521) (lf 14027448521)) (node (lf 201218144714798) (lf 9076743918260092289038) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 47830836387863) (lf 9371756716550672252944) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 9371864826031473524794) (lf 8389107741) (lf 8389107741)) (node (lf 135804250415315) (lf 7748263089678137262088) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 7231862351899992031258) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1318945) (lf 7600770212876601507868) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1157533965012746248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369933) (lf 9003056017858387312648) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 1126008769500200996) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 1126035160866668626) (lf 92919001391241)) (node (lf 19998916654) (lf 9372026940224896368670) (lf 19998916654) (lf 19998916654)) (node (lf 14027432139) (lf 141303619682326) (lf 14027432139) (lf 14027432139)) (node (lf 1908841) (lf 909805195020648462) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 3506557) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622757) (lf 9371864819434403758126) (lf 12416622757) (lf 12416622757)) (node (lf 63228026216531) (lf 1157536168062566468) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415253) (lf 1107970178647539734) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 32437673631771) (lf 6346382606463792283672) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 9372026963314640552008) (lf 12819325111) (lf 12819325111)) (node (lf 8120901717) (lf 693629111150755848) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 7305793443383040573466) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517413531813) (lf 7600842270470639566876) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173319) (lf 1157509776025010188) (lf 127007486173319) (lf 127007486173319)) (node (lf 8523604059) (lf 882782497342144524) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 7453367402570055188518) (lf 3375385) (lf 3375385)))) (node (node (node (lf 909811796654784651) (lf 3440993) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3154436111) (lf 7896107275837910876200) (lf 3154436111) (lf 3154436111)) (node (lf 44535523139655) (lf 1157536165243994138) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 6125057700878335901710) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015049) (lf 6420151563962208682000) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 9371927869829187059758) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230532) (lf 1107994370789785670) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982748884) (lf 1098969576328445974) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 837756402579759242) (lf 9371657641756916432920) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564857) (lf 9371909876321398472788) (lf 1564857) (lf 1564857)) (node (lf 51133398278219) (lf 7748326140072920563720) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599005) (lf 9076707896060143026202) (lf 16980599005) (lf 16980599005))) (node (node (lf 161631833538599) (lf 9371873816738053865500) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 141304022532108) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587295) (lf 9076491715581447454732) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 9002956955159259398182) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1155205) (lf 3424565) (lf 1126034060415500356) (lf 1155205)) (node (lf 57727112241161) (lf 8855220868584682405918) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 1044923633766301710) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105553) (lf 9002893890470824935436) (lf 2105553) (lf 2105553))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 9371729710346070769708) (lf 7583703081) (lf 7583703081)) (node (lf 999912930287337614) (lf 909817295487451172) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15369609389) (lf 7748524301755060109326) (lf 15369609389) (lf 15369609389))) (node (node (lf 14295670941) (lf 6420241635954756255760) (lf 14295670941) (lf 14295670941)) (node (lf 12819325083) (lf 7896134305132256542774) (lf 12819325083) (lf 12819325083)) (node (lf 48934106488855) (lf 1157560359734657128) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775440055) (lf 137452510068758) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 34636696870927) (lf 7896125281440327368728) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 725157614459142152) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 1126007668109508616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105593) (lf 7305793448880598712356) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 9076743951245441122378) (lf 40134926016521)) (node (lf 128104984289417) (lf 8043699237328807100446) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043708269824413548682) (lf 141300398063638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876165) (lf 1126015364959453196) (lf 1876165) (lf 1876165))) (node (node (lf 1216014783430770703) (lf 3408249) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482805) (lf 9371756733043346669614) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 909818394999078950) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161131920359472) (lf 1126027459721756686) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 47832447049751) (lf 7600959357463881646096) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 9371927876426256826426) (lf 16980091067) (lf 16980091067)) (node (lf 135804116164807) (lf 1125976881783472136) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 8560027925209495666714) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270353) (lf 6346436651858344083484) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 1157540562082611208) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853197) (lf 639588114377064460) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 9076707901557701165092) (lf 3326217) (lf 3326217)))) (node (node (node (lf 6198790635083801870468) (lf 3277139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020201997) (lf 7527055300772736909352) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 141303753916438) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 1107963581577740302) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16443154597) (lf 8855364992568851546158) (lf 16443154597) (lf 16443154597)) (node (lf 12470512453668972429395) (lf 1157552660737228868) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528305913909) (lf 891802890870751254) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676955) (lf 7895909108658213191704) (lf 3959676955) (lf 3959676955)) (node (lf 12819292335) (lf 9371900864724097204300) (lf 12819292335) (lf 12819292335)) (node (lf 8120901657) (lf 891787497707847688) (lf 8120901657) (lf 8120901657)) (node (lf 138004481663163) (lf 9002893898167406329882) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 125906229502117) (lf 9371765730346996776988) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 882794047046451212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376054815) (lf 1044912086343401484) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 9076680881059448520742) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 9371864816135868874792) (lf 3154436111) (lf 3154436111)) (node (lf 5302214671) (lf 1157540563290570778) (lf 5302214671) (lf 5302214671)) (node (lf 9150666052579048063144) (lf 7748371179367729233934) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114908697043081) (lf 5829873768000938803216) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 9298276001523035996206) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 1044946175029739594) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135041811574325428) (lf 909834881834975254) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 981886983952621706) (lf 6420241640352802766872) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548473) (lf 9372062998708729348180) (lf 1548473) (lf 1548473)) (node (lf 12765570287955625000986) (lf 1125984578364981256) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445872513900345000124) (lf 9076743924857162055706) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100616656707719) (lf 9150566931048665137180) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 1157509776159227918) (lf 110514274869385) (lf 110514274869385)) (node (lf 761937) (lf 7748371178268217606156) (lf 761937) (lf 761937)) (node (lf 3162407) (lf 1126027461332369446) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1613957) (lf 3522875) (lf 1126010970805190726) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 7527091324072197799966) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 1157559254183215118) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 7748524300655548481548) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 7527172396562072010796) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 945846090358997028) (lf 5436465169) (lf 5436465169)) (node (lf 1080992568731861164) (lf 1126008768023805966) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 116560313417880) (lf 7600833256674315042832) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124077) (lf 8043744286519220420662) (lf 4094124077) (lf 4094124077)) (node (lf 65426781003847) (lf 137455463571574) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 137453047005206) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798358) (lf 9371900836136794882072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 178126521466949) (lf 1157509775756574728) (lf 178126521466949) (lf 178126521466949)) (node (lf 9224362949183415074970) (lf 9076689871766028861448) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 9002893903664964468772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 9076897073632771997770) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 8855364983772758523934) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 141300800765974) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 9076897039547911536652) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3506553) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515701) (lf 9371765740242601426990) (lf 1515701) (lf 1515701)) (node (lf 16174948497) (lf 1044926383820439590) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 738675003700232214) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10330573028833030774806) (lf 7896125277042280857616) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091053) (lf 8855365006862502707272) (lf 16980091053) (lf 16980091053)) (node (lf 1108004270019068102) (lf 6124958618387998687240) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445854497302812360920) (lf 7231871359099246788634) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319057) (lf 7379472334386467536924) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 1157559253780561928) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353237) (lf 7305550241306580729868) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 9076743930354720194596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7379454317793767399558) (lf 3490133) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686285) (lf 9150368779262130241576) (lf 11879686285) (lf 11879686285)) (node (lf 14027432133) (lf 1157515274522755098) (lf 14027432133) (lf 14027432133)) (node (lf 1621361843598065704) (lf 7231817309306648477710) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44531361898509) (lf 1144024269602144328) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405111) (lf 8855392014166615818286) (lf 16577405111) (lf 16577405111)) (node (lf 119860996235458) (lf 909835987185123398) (lf 119860996235458) (lf 119860996235458)) (node (lf 13724918087124272185396) (lf 1098968476816801814) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 102815008792731) (lf 6420178589958019465240) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325167) (lf 9372081008709192351820) (lf 17114325167) (lf 17114325167)) (node (lf 14564384921) (lf 1098953083653898248) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034554964132026) (lf 7748524308352129875994) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1026919682362613892) (lf 7527172387765978988572) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453701) (lf 909815644810723340) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967070927) (lf 6051225687487578062860) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 9076689888258703278118) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1207006484530167821) (lf 3260771) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 104465417232550) (lf 8855392010868080934952) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912858300615) (lf 1157559254988521498) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052578913616040) (lf 1125990076325855246) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252850312) (lf 7526974222785304559632) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 1157560357721391178) (lf 14295916741) (lf 14295916741)) (node (lf 69827109511255) (lf 1107993268392067094) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958042) (lf 6715398552731947221016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515697) (lf 9372026973210245202010) (lf 1515697) (lf 1515697)) (node (lf 138003542139083) (lf 7748371176069194350600) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893308837950) (lf 1126027460527063066) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 127005875364007) (lf 9372062967922403770396) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 1157516373229092878) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827037) (lf 7231871351402665394188) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 7748524331441874059332) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p42786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e1c684af0bbe45bc8af861b084e15841d74bd997ae2f641c551738c0a181c1c55171874216f4235516f8b6a16dc1d7516d884e123a8b5c9670156260a8b4c82306d541ae30e906b0495457e257915f0c35459e0368492945728ac05780ad142128ae51580ab158d459611c82430c8a082a8b1c38d075945860e78242a2bf0fcc247515d871e0f0c006513d80ca027243bc7ad10ed2a8e3d388b8954317f43ed88c910d913162d184c482fb44f40be451d95422a8c3c7851c898b172c262515b8e9e16722e2c1bb0b8a026c0c844c58a8a13142fe84eb22b321b48abc8c910b521ce3d588730bf9234e46a88d2a2ab09040168418a2a7159c3a15151992632441c5514f8c620eb28a6c6810d45452e18c912d85c20ad2339c6730e89204e8968812a2931a0434f4bd397a62f441c5514785460ce40e78268995732ac656838aa28b06f489b86130715450e322862aa28318b4315513f86720a8c1c541a58372069289ec7e106d61eac414495b837206f44ad513b805a0032167c2cf044a077a892c38d224944e62b29136a1670b2408d4569884242cc1264149837a15a40a45137837a052289ac351063944ce0dc835303491efe3df88c31095437630e90dd03d544c605b87c1107d44ae197912aa25f02dc3fd87c1915e1f0228ec51d0a2a17f21e9c38f07a544b644f87dea2571e342d9836b0306208c894c8c90fb5449e1b5889d113e209a892c4ff09bd448e1c683f507a5448616482cd1bf5447e31e862aa23b42cc211511b85ae078287ac38706ea09fa841d0f50771210e43488428f3f1e7c841511984d6093a88bc26f049d445601180d0a22707ac888c1cb221f43243fb510d8c26181427f854109b942e603190d090231e643cb90b88f471e8c408510b90220e6c884c7a31071441e2129105a166093a881d0a7077144063d18800a1ff20041de90fd8f46211287dc8c30f7d43e63cc87970cea19dc1ee90f7841a0ee40f590f5908621a43ff50f3802a0032878c39307c60fa466d905717852c963cc87970caa195c59250b98caa195c5bc5057802a423a62fd0b90c391e76457884c84931e543c986810eb21a043ca879303aa1e74124875a979f1e8c3fa424983c60dd41c3827f061a0e0c1249057049e2024406879b0f3e1fb443e861d0c6a18e43168d091942341c11d821503961b345434249861a183430285990c6a18e43168249020e317a124c2710f321e54124825104ae1a8422e8107179d09261248809101a1e6c3cf87ed10fa18743618a6103911e763ce860d0c0a07542cc909787224256340862aa0df1b0c8374af38c6e18aa3cec60d0c0a07542cc868103c61e543c9838706ea187c3ad830d04fe4254138905f101620343ce879f0ff221f484b8d0915e6436e3cc879521b52bce3cb86170c26334c579861d0d823434323864119ca104468383e303d6194c56550eb8722006c22b83aea12b1a043ca87930eb6187c3cb909521d543be0e690eda1922022875d0e70d86041c63f50e98c82190c68d851f19d9439e186906ea1cb0464006485990d2216242bc89110ad438e12890e184e2092a86fc61d21bb1fe4461887aa1b7115434d50d9842a072a86bc27703dd075634087950f26163c0ea875aa1ab11cc67850d387c60ee2868c01b0019433e30f87990f2e185c3098643082619fa866c4fd0ddd432e321848ca19323043f650c791821ee2862d0810845430e834884ca17b1e5c3ca85010ddd42be02180fea0cf03ac01181e980c6034a0eac1e90c3e1e643ca869b0d3a0c341ba81e3070e09fc85e879f0fe21fec41f887d0ada10fc82f880f0f42213c21182510c3e1e5c3ca81d519fe419c321908b19f61bc485d82b7193242bc0e3506799fe09c430f81e30f321e5c3c98ce10c9a419c0f5820d0cfe0f741dd870321831c2c57c41d584e2187c1c987970f26185c30686470c82338483381eb05b242bc39382b104ca144c26c81d508d60eec1ee83aca17f1c0c5b650bd901a417a85dc7970f2a0b2c37850b9910242de8588424a16b21f484541e9861a0e4c0f4862aa167203c858c869109d42be64c821519f12bce3cc87970f2a2bca840c84f0c3a1e8444041e983c60dd41c3827f0f2e1e4c31a86370c7218b40f490810e4907a60f4905f101a1e7c43e8a61211632a410a8d1694c3329c10a8d1283d307a466d907119b107a61c1838703c608ec54387990f2a07a468d8d1704e2417c52e8a6110121944369879b105e0e720f4ca870f2609c482f8a6310161c043ce87f903d12a1e3cc87970f262a3454386a914bd42b6031802b001942ae239842521530ef4853d08510954296211839f21472124850c8c1105d427e3cb87930a6e1c8a637c20d03d530fe6378103187d2bce30e8af10d922bca84ec27120be426e405879d0ff207aa84cc2db03d9425e3cb8795212b0b343785093801e18a4848c063211f008c006508d80c60032845c6c10c39422630e83bd210f21ec842c8c31079420e406824ca1030b64833507f8c3a41ac127507d915e203283dc2d9061a419a83cc6c10f3e41de43e861c95671e5c3ca8ab315b21b5456d507599da11cc67d50738a761c8a838c6c120df417c836c61d20d72034834c8af10f9419e1389065a0be07bc831c80b20c3230c3fc505f84e2093a82ec27103dd416e17290598c921c9282bc2711979) (q (ReplayFast.packedGroup 6 0x1e943d588990fc21adc0c184a7095601c4589893100aa0402402c7990f2a0aec34d869d16461e4c3cb8b29164e1e244028739116e22e445f87a50f4e1eac463889b0fae22f44c681b5028600c404b893111bb0a6425586b6917b1e543c98b2b0f1204340858b1d15f616ac403c3290ed5201617b82f1131a042c57d47d5865e16cc39c876b0bf722dc2fcc8c9118d0886836824c809b1e4c3cb8b29009a29ac17a84c30f321e5415d869b0d3a2c8c595878922ae2c748d188bd0bf21ce436a8afb044217ec04b8931006604444c640978c2e0e241c380968bf71e643cb8bbb09fe433c33b42218f261e6459382970f2e2ca417a8b230f1200c41108805100e1e9c3d4889b0faa1adc2fd84a70956050c589893100a226322fcc7890f2a1e4c595879716522c8c261804d14d60bd48ab91a3163a1e64593829705761a6c46e86170c2617e42a485530d6e2c84589889b07421e9c3158805078a08840188412917b1e4c3cc8b27052e1e5c59482f50f2a0aec34d869d16461e2430b8389070e22e445e87a70f52226c40386b7044212ac0188931012f025c08051578da6153c2d5873909da455c45b51a3809a1e643ca82bb0d3610fc34e825116461e4c3cb8b2916562c748d1850109fe344c66b86d50feb1fd41cf51a38f262c743cb8b29087e1e5459587990cee191433f83dd0742469c15b86d50de2468a8d3d1a71962075466e51a98f361fb40e651a787321fd641c8bcf039901363cc879505761a6c21f869d04a22c8c3c988dd0f2e083402686ef0de218ac27184fd056e073c3fa8645234e46a28d7d10f03d946a61c3838306fa0dd464781d51955469e0e287ed0fe61e6c3d087f7106e0e7c0f68cb0a2131fcc136c869106d01363c987971652013458985530f3208343ca82bb0d3610fc34e825116462cac46e826d15f6073c31591a90da62c7427f8111022e26344eb91a70feb329466b81c70fea44241cf51a78f2a1e4c595832f0b661e5c59482f7036a0aec3cc869d039e0e0c322918d0062050c3e887a50fb6060c03891a6a353344c32291a39986075468e426d8f261e5c5948b130aa61e6459384a70f2a2c8c5958789070e0dd436a82f11a261ce433a86451172330c3d3889b0d6e09b413f8abe809b0aec3c988dd009a2896333862a809b1e4c46e82bb0f321e5434e869b144a2c8c3cb8b291656344c36a804d15f528963cb87950c2e184c377862b0742199c51251a18c9618aa591c7930f322c9c3cb8b290ca22c4c3298a6b0c9e0aec46e86170c260e1c1c183750562013430f86370c72106c11d803100a6012402a820b126226340db829909560bdc2ab81430fa61e9c3e480e701520a0a026c7990f2a0e1c1c1869d0d36073c1218049009a00340459146962b22ec4654a2588221e5c3ca8387070618ac378864b039e08ea40bc6830c4a18843cc87970f2a185c33b8675039e45c435242bb8c421e4c3cb8b290f2a2cac3c48a25038200745918afb03c21b5419482f10d120aec58a88170b5e1e9c465876a96470b245124a9b8c4242ea512c7930f2e2ca43ca8b2b1536289457d86d50c421bc4585c6811a392a6e34186210f321e5c3ca86170c1a0e1c1be82690d4a11ac54d850f0ddd2a6e54d91a0944b1a04341861307060df41ba8017144a0ad48d1831d2126061489b811c944b005c34086830f261834302837d06ea044408b898d13ae289418e859d16162c8c58dc15519152a6e34086210f261e5c59487951656185c1c4838707060df41ba86d30daa2c7457d8111022e046415a898d13ae0c740da82f70aae16cc197814b02fe1f6c3d287d1028600c451291a70202090c498803314d528963c987971652155c17b81b50f2a2cac4eb85b3065e052c0bf87db0f4a1f440a1803110da1e6459388dd0f12185c1c4838700ca003454d8689162a027c25180ff0bfa030405e8b1b0bb2289254dc0310c421e643ca87930c2e184c1c383830d4a2a6c23391298836090c589803914d52a6e8d380710c9e1e4c3cb8b290f2a2cac3cc878915361a74352832d0c4a1a0433b86752352347437786f10222045c4c689d7036a0bdc2ab85b30e72060c89488b6a35b0e6c8d5c61d105e230443c51a98f261e5c59487951656237430b861307120e1c1be83750da61b5458e8afb022e0ad418e8065227a003402980ff005645da8d3c7930f2e2ca43ca8b2b0f32185c306838706fa09a434e86a50c4a1a0c33a846b07421bbc58e86d3234146963cc87950c2e183431c80210d3a1a94341846aa3471e4c3cc8b270c2e18141c383750506124c55f86ab163546865f38793070e0df4653826904ae2a6a8cfc31b056946762398cf2a33718f485d519980d205da8cbc31b02dd4656032800ca327185c309801b001e106a3d8c8c10f6107563ca879303aa1d6287ec80121fa0eea8c8c38706ea00b4015827ca31f01a400643478f2617ac30d41658b7605940c842e9868e0ba41b5518d8546073c11c518b8f1e15242e585fca31315243c782ed068e1c0c1b58737154620921edc38f07b545de25a9176a30f2a840c151858c0a12528c1c26f1bfd46061ba86050355058e0b1800ca2ff18c41d751598bfa456427745a38f16168c8bec5fd0efe234c4355175837616ec8ba517b83760cd41a7838aa2f318cc0ef495f815e02b44af51778742104a8bac5df0c35) (ReplayFast.packedGroup 6 0x18141be832f06460cb44ff8b3b156217140b3815f02c62e0452885d10d9e17f4262886d16fa1e9442d84eb098614ea367c7930f2e1e645c186170c0a12742558b6d12920304247436589c618dc0e3846708aa0e5421f85ab0f2e1e543c486d30a9e13bc42d885d0f4a1e9c43688cb0ed60d94197832d0dde1e246768cfb17ce1b3c21088490f361ee403f46cf88de11c42fe41c789c6071c33fc38d23b9071e8ef87950f321a848e281970f26185c3098605070e0e0c1be867f0c4618e43168411038e1b4c6768cd91a260e5c3298a750476090c012801104d20034033806319f6307c24784751689071e30b8613082209443cb8793070e0e0c1be837523ae2d4c66c8cd722a2195436786d9038e47863f6879b10f321e430e467fa38a1e543cc86a1032e138c3cb87930c2e181434d86250c521a0c24691e10da61b645b68b090cfe475c6658473199d19fe3cc87970c2e184c33b8675228e104c007867f009204748f1c0870019478630b8605091a1e4c3098ced19b233ec1cb8473168a10442098b5b198609c487c51dfa38a065c27187990f2e1e4c30b8613070e0dd44718b830da6477466c8397169e1044209862d16b6330c13f827115e9477631b91d8a3b71cdc37c8540a3b3007c1d7517f803e45fa8ebc7970f26185c3098395072e10445a94479865a1dac46388cb0f4a1e9c436885d0bfa13b423c851b076947563ca879723a70b3437948ab918622aa8e8c7970f26191c39251cf80ca46028d8cb2b07d646c28e6c1cb23970adc37851c9802e471e033800ca38b0b343525109a2120e728e1c6571511470631e81dea37f194c53a51bd8f2e1e54086810b0de546ee30b861308361e643cb8793134626948d98994a37300dc5dd51b785ce0ac28dac38707060df41ba8025228946ce3288b2b19ae46c61f28ce8a34f1e643cb86130c2e104c33e879316a626945468039165545563cc87970cfa1e4c5c189a315122d3c32b80391775430e31787970f2a2c4c08b86f0a11f1e643cb86170c260e1c1c182390826191433a40418c2e0e241c383830082423c11c508d8daa0ca415c8739102a232445b4bab88160eaa5afc39f16bb44240e54b5b8f321e5c32282310ced2d660198bba96af0e0c121823b004a2d56007800c967b421c30e4b1d84fe0a0c014908c961718f488d4aff8c2e184c1c383830092455253bc61707120e1c0298100947318cc3cc87970c8a08a433b48178eb634620ebc61d218610820cbc7990f2a0e1c1be86a1032e075c8cd826883af065c3ca87990d420e1c1be8a3904d21e4c3cb8b5d0f2a2d7c3698b5715fe065c3cc86a116b6073c0eb8a770d36194c34088171a3128e657f81970f2a1e6435087930f2e2d745ad8a39039e075c53b869b0ca6189433b8d1295ff065c3ca87990f261e5c5ae8b5f15fe1a9436a8a390c722c2c34d4acf8052003251cc7950f322eac35049998736238688481c8914303a458e87c88d4b1e5c3ca86350de1065e3ca879916b21e4c5ad86170c0a0e1c1ba81970c6a1a6c34190930506124c56786ab16a9065e03887950f321a845ac8031234e2284352879311c21e5c5ae8b5f16b60e246898b910ca2194c59e8a770092014c02a800d128226640328063010e0a6417b918118fe307c4f4912b032e28e28d3c7970f262d743ca8b5f0daa1b4c57f8b57022e04444f48999036616cc19781830aae0bdc0a190cf8fb623243e84b598f2e1e4c5ae879516be2d6436a90cf15fd2d663ca87990d4209943cb879316ba2d6c1c383831142090c53b86531a2618d434d8b2f8d023462450c7950f321a84038879316b61e2430b8605070e0dd4327862d0d361a043418b2f13d2024c4a081b7053212ac35b88a10f561f3407280a90506124c56780af16a92cbe3c9879516be1e24306860506fa0dd40d985b3065e1dac46787ab0fc206040a5831d0b3a2cbc0aa8b58a3471ea444e512981820032867c7930f2a2d7c3cb8b5d0da62d5c08b89e9065e16cc3c481b300e2060c3f087ab119e1da2847c02901fd1a963ca87990d42005c84746a18d4a1884350508f803a2eae1c3837d04d119fe3cc87970cee015433a467d8cfe187c33e4b2b975e2eac1f18bba9653099434e4b2780820032591c387070608ec1208013211d2c863cc879703ae073c33f4b1d8f4e1f4c0a14b138c5e2bee3cb87950ddd29ae00b800c93af06444c6c06d001924c6044800c917b0eec399c39d06cf428441d42bb8c260e0c89b404d8f261e5c594879516561e24591804d0c3e18b431a8725171e345c68987330da61b543988b1d15f6045c08889d7131a16cc19782bb028620143e842bb8f261e545958797165201343168b230c6a344c3698b1d0daa2bec31b86130222263431c8617070e0e0c0189128809b0aec3c9879716521e643ca86130c1a1a6c02683670a9e154c2ab8b1d162626341d0851102221bc21f6c2990d6d0d9e02687990f2a0aec34d8b230f261e5c5948b2b0f12184c30683670d8e1b4c36a8b1d15f614440888117072a0e844c689d7162616cc19783ed100b1e94463876887db1e4c3cc8b27094e1e5c59482f7036a1e2430986050fa2211c45b813f07da1cdc29486f90a7a2c821b3cb230f261e5c5948799164e1e5459587890c2e0e241c3880513ae06cc2d9832f0faa1dac1b382f505ee231c4678a6b131a))) (q (ReplayFast.packedGroup 6 0x1e8441d87f30396072415b8479024212ac027893a85171e5c3ca862d0dde18b45ad843f19b233b414586410fc50a2e5ad8cc31722193c3cc87970cea19dc1ee820d046a329c1cd882f106e1e6c3d087f710761fcc0f681eb0776072c0e4828b06524622084c0c50da6014427187990f2e042401286cf0c5a2bec3f186410f9619d23f1ccc3189e0e0c1ba82e71a360b6c02647cb809219da367c6170c261044367851d238a344a367c02500020e1c1c180450476127616481208213042406286d300a2138c3c986170c2618141c4838707060dd420980ff093a05a48ea8bbf1a26307c66c83eb0a3a24ec12081f3230a06b4515449d8c2e0e1c1c4810901fe014430980c5038e138c1c18697226e127228ec7990f26147432891c28a3b1e643c991bf169d12763098617082600043cc87970242127433e8b21211d1276309861708261e4c8dd836522aa46cc49d81a114e90d961c3838322c106863298b588213000406286d300a2071c27187990f2e1e4c30b86130c1a0e241c3838306fa0dd405480230052104c8a2811d0242042423581010d0606848c691550cfa46cc49d8a750ca62eec01991ba8343184c30b84130f321e543c98387070605a434e82410c6a18e48aa8bbf1986329c8d9821314e904261c3837506fa0e0c8a286130c2e104c3c98071013602540b491bb048245548d9893b095604220b4c7990f2e1e5431686750c4a1a72084c1b70a9e1b4c3cc879305ee042407180e5006a0a645a74109836e16ac3cb87890c2618143e387c90f961e943d387a910b6231c3e9887109da1dac0a1813f09860cb401a853b0a39031602881c70b56138c3cc87970f26185c3098b8311ca05a408489a50aa203140008007023a04841b281a100e2117404d8095030a2ac44a482930d9e008c014849d0826469c59186210c4a19d2367c7970f261e2430b8605071246042478a5116da176405685fd01ca443443841a186ca001c3cb879311ca1e2430b860d07120e1c1be846b03221a0c0a5849d0d9e03f421e8b6d129205840b38a511676176405683430bfa0684262886a8d9f185c8c2449d800e1e5c3c988e50f321e541c180230052469c591918d0c5a1a721b2c7930f2e1e645c1861707120e1c24e84ab0d9e2db44a4845d018203f2062c1c7018a00441b287930f2e239427186170c1a11ac306838906fa275c08e40c58f261e5c4d28799038e138c3ca86170c2618341c483870826469c5a9836508d604043418949006a2cac3168b130d3a423c5df8b2101890d963cb879311ca071c00b8931021f138c08e410982d21e5c3c988e500a2071c2d586170c1a0e2408489ff065e0d9436c8b09021e1f8c006880514a2475c44b846b0116021489e80632301475e30b860d0c0a0e241ba803123ae06a45cfc06d08d520163cb87930c2e18341c48387173e00c48eb846b00da2014215806b17ee2db407e80ad1291475e3c987970f322e0c038808b010a060c55889490fbe0a4c25580e9221b1ea43e54b9f8f261e5c3cc8b830f12185c309860d0c0a104c5a9854d094e225c235807100c6461c24785d916d9225e3cb87930c26185c2098b5300da20146338c6b07ca2e7a3f1c38707060df41ba91450f261e5c3f28a51000e27fc30b86050046225c5b6848f084e11740b887e28fcb184c302838907060dd489b802303591f8e30b860d08d610743cb87930fca29448868b6d084e2e040a885d118ce05fc27287e30aea1eb63d68866a21b0e1c1c1837d06ea451444bc7930f2e1e645c1803f0046011c022894916a62a3433e80ad0caa306a3f2c60507120dd40d443658f2e1e4c0e38051021227fc197816911ca16ac27187950f12185c306876b119e1eac3f0818302fe01c423587e5021e201400691d306c920160a587970f260e24217806b170246040a88a508fcb1e5c3ca87930c2e184c3798cd919da048c0088413177e0f945a941098f2e1e4c47286170c1a0e241be8109237a042c58486d906ca0034044846b00da06421b2cced19b2185c3098365008e104a1b2c7990f2e1e4c5a983e507c62efc68980450cf905a63cb8793036606d44ff89a5237a042c5c880c58db22c22028c1c709c61e5c3c9861707120e1c1c6801f0c6e119c1d68365018a06d40db89a51292014408040c58f2e1e4c1b2801f071a138c31b83ad038e119c22a85ab0c2e184c302838907060df406285f30a8a15445be89a5100a052c29d9137008e014426f800d129205a40b2816d00d229444ff8b3b091e0d0c197817f16da1f6405687af0fca0682402c79306ca1e5c062854516fa0e342718637038e11543068605100a16642ce8681049218ac88687970f26185c3028649091a32d465c847316d92016309860509be14ea275c897098b23543f240c58f2e1e4c1b287991706071c22a801f072a0e342d587890c2e18142628805018a475c2fe40c5838e0e341ca801f08aa0d9426284e30c6e0eb427587970f26185c30280c5170205a452885d9162b12345b641698c260e0c0b48161001a04740239136818b1e5c3c986170c0a17342e88b6d14a2123c06580c5001913ae2d587970f261e24306860523be2e042cc84c309d61da458a885ca3bf1e5c3c9860507120dd42e881a914a1475e24e84ab0d9e2db44a4848f01760032402c5ab0f12201443644c58f2e1e4c2d587890c26) (q (ReplayFast.packedGroup 6 0x1eac46787db0f4a211c3e3832f00ce019403180310f2e2e0c3c486170c0a0e1c1ba80830116251c0cb84a501d2038c1468295015a2bd45448b6b04fa015424781f1169e0ec42a983ef230e1dac0cc872f23a2320a1f3c7990f2612a40d987c70c260e0c0748031006a0eb689b89a285e306cc0a885d115420602174c7990f26185c3068389070e0df4235842f00d601b42158b7f01fa06448c08b6b128e27f452780ad02a22fda149cced189e1e643c986130c0a342429d81c78a422dea0d0c2f70e6a050c45f816990ea1f5a084c259012e0f8c05fc2711981025e1388cb480831e643cb87950f261e2430b8613070e0e0c1ba91c50082104c05f864f0c5a19d433e81690c4a1914320869b231a09fc04b810903422e0c4a48b0915f2129c0db829906521adc44e87a9104e0ba4173804c8343184c30b84130c8a04241ba838704fe1e4c0e3855303422adc12c83e504e22e9a12cc27119610686327878905e24232084c375070e09fc3cb879316a62bf456686d504e2330a05fc6130c2e010420991c500a21e643cb879307120e1c06288df169e2d4c5a48109171e344c36a8afd022e044408c89e123760bdc12c8a75052e068449d810101fe01c4031912b001a02f405f8a3106962b3212cc041018a184c30b84130f261e5c5a991c50212344c36a8afd0f321e541c3838304860d9431c82590d3904263068041238a184c3c98617082603143cb8b5311be1e643ca8387070614741218241003a18e408482590d361a7404b836504ca24ec57e846b0daa2f9c06e8c1f051701ac56742598f26014430986170082104c5a4879716a647143028683091a2d1412c8afd0daa41d212cc1c10f261e645a787950c2e183408b81cf13c21a8455281b30b660cbc235829300e20964409818282131e5c3c98b53177e1b541648afc80831e643cb87930c2e184c1c4838707060e3400f8637008210641d583ad08aa119c27f810102122e0c5a9894905162a3412083e7088e2ebc3cb87930c2e18141f68b14888f1e5c3c9860d0c0a0fa401a8bdd19ca33844d280dd236a301c00680690b3231ac2b98b8087cf0e0c1c387970f261e645c186170c2610645a98389020225241458a8d04820a640db84a70f1218343028ce91776341c5f286b707ce037401a8899113a306c4d287a50f5200a4088810d0fb621c40068b0913fe01a419485b302fe16642fe857117010a2e32a91b8821318dc00f838d0c2e184c020841907561154302848d238a010430b8613083218dc00f838d075a0e1c1c483ab08ce040414584550f321e5c3c98383021209041b48447169e1aac56681f503e2112c2398ced0e5e1c94678444b8f2e1e4c67d872f0e4a33fa223c7990f2619444a383ed0f321e4c6768baf0daa00d4583811113450fb61f4847317650da6674847319f10a2e3cc8793168a2dac4a186511776344c01a86d5133a044458041098c2e184c20c87930a3a33a45dd8cf908e62d1453e80371285010631b801f071a47143cc87970f26185c3098605070e0e0c1ba80410756453c33a867d02d2115427f86450c8212348c6853904fe04240e3828b06d21aac5a783b316f50da63c98b6516021b548748d0885172b3456e83b315d5071e1ba838704fe1e4c6768cb50daa09c455b41098f321e5c3c98b8316da1aac57c40418c6e01443cc87970f2a1e4c30b86130c1a18140208b7722ee13fc0cb869b0d021a0c246859716da2e0420f8d028083193c02887990f261e2430b861307120e1c1c180410212065c233917702022dd45b7894509560a6435b889b0f4e22e4145836905ee071a1b4c7890c2618148ed428b8f26184c1c18557038f44dc4cf41098c9e18dc1ca838d238a1e643cb87950c2e18343028389070e0df421f86a122fe1a6c27f86250d021a0c24686770b2e126c22387a5113204240e3810104d2451c51c828b0daa33b467d8cc304e211cc87c428b8f321e4c3c4892f07da2c1a0e3c5af0f261e24309860500e2112c42a87a90fbe23340e381830a762c0c08b89f283070cbc0c141098c2e181424687990f261e241b48b8b171a1adc2398b6a808301443278637003e0e541c687990f2e1e5430b86130c1a18141c48387051645dc27f81970d421a6c2d786250d021a0c24686770b2e126c22387a510da2264084810101060994020800c821315243cc87930f1204242e985fd036e0da435b894682132d9c4a181b70211111e24d85af0f261e2442988c7038e11e4225844700e2107c8a38b0089371e643c984a309362daa23cc7990f262dfc58284a3228e01c4225428b8a260e343cc87950f261e2430b860d0c0a0e241c38b7523ba11542338101128a06dc25582990d6e226444e87a50f521f6c438810916e213742cb85990d021d6c0a5816713e216cc197817e838f1b5440341098b4e462a062d1b11656332c1f48cd680a31e5c3ca84e3038e014406286d302120a2c8e986130c2e104c3cc8793070e0e0c5df8cd919da0f945a784790d9e29d4121862d211d1b3e3cc8797041a194c33e8d1288f31e4c46f801d0c721b3c006428b821203142a786d300a2071c21f84e30f26185c3098011051610448ea8b911a263364676851d07c6237c0068479194e18e4367c2c90c2e18341be812303c2026c5cf85c488f31e4c3cc8b4f041a00442d584e30f120e6c41788370f36) (ReplayFast.packedGroup 6 0x4645a78035020a2eda08cc7970f2a185c309860d074a106c28881190c5e1bc2147c13f00da1e543c98799170a0cbc0bc88e30f2e2e0c3c486130c0a0e241c3838306fa0dd42b6828f0be617342e885cb16d6293c5bd81ad0196121c2a086f902ea00340c18011228a268c1f782f70c9e190439b8725116e0abc3d28b07102a1b5415c436384d21a72147c56d027e052c20e87950f261e645c2832f0b6606cc0bf87d90fc21ebc3d58863119e15d4261828e834318141ba8389035a1e643cb87930c261f940158029134614ec39181a08697007c006428f827e01b43ca87930f322e1419785b311c61e5c5c187890c261834341876b08761b1c36984550a222dd209fc7930f3204fc14789a3043e471463f42f18f56233c3b5428f80a21e4c3cc83750c0a0e240d48127149d026e3c9879906ea181402883890352293c3ca8b850f2e2e0c3c486130aae0bdc097812d16f6013426c853d0df20a3c36a809a851f0cbc2d987670bf61cd209fc10300a301443d288c70f2a1e4c3cc8b85065e16cc3c4876881c701ac00640838f261e644638795170a0cbc2d9879717061e24369876a80a31e4c3cc81b30f2e2e0c3e880511346155c17b813e80a31e4c3cc8051160e087c1668c4e80a31e543c98799170a1e5c5c186d5238a313a027c7990f26013c3ca8083002e0144471800d01c605e408d41838f2e1e4c82d40838106005c02887930f2e1e645c1804f13460bdc2ab81b500e21e545c288e30592126c0068063051e050c3e887d30f4a1e9c3ed87c9030627f4043808101122abc4a3819705221294074428f8f321e4c30b8389070e0e0c018824301fe2a2401989468107005c02887930f2e1e645c1804f13460bdc471864f059a00340328067051e2dd43168082851f1e543c98799170a1e5c5c187890c1a1814369915718fe33ec26185730b322dfa041c7970f32020c322867516b60a3c1fa87930c2e0e1c1c4801700a2238c166800d00c603fc4a3849b06c6293c5c1804f13460bdc2ab81b500e21e545c287890c26183408b851113fa0cbc0c187db0f4a1f4409f812f16f60efc26c8b6b16fe127c178428f8f261e6430b83870712005c02888e3059a003403180ff128e019c24d8363149e1e5c5c1804f1346155c0da80710f2a2e143c48605051e123c5b585d9015a17f460f886d0da61e941a58b7489371e543c98799170a16cc2d589fd022e2dd2225c7970f2a43321e3c8bb0fa50d8e02887990f26238c535838900c6473a041c0510f321e4c4718017001a1e643ca879307120e1c1ba806300ca0d8c13e918115ea293c0558947010a020c350436380c601945ff824918490cb63188674865309f457a409b855e2c1a04ac00700021e643c987970c0a0e241c3838306ea00ac01681ad048208e452786430c660f1c33a8b7b22ba04bc5b580ad17e5024e00380010f321e4c302838906ea45740158b6b173206b40568a4e80a31e4c3cb87991706013c4d182f70aae01c43ca8b8511c60e0c1be805106c60cbc194832d13fa2c1c5578185022e17140498197128e129424d8031006a00cc5a78a8915fe46340e7917f0cd600b484740518f261e5c3cc8b83009e268c17b855700e21e545c28789071201442fb85b30b5616bc4fe8b75032e061408b809b012a2c1c55789470daa0a441f69181149e112c39c864f093600d40198b4f15fe2a2224dc1b5114111e63e988bb0f91112e0da88b9117e1e9c3d587c9104a1f5c072836b033604fa1f6c7950f261e645c287971706045c58386d51346184c0158023005245dc1f78b4f218600d45df40518f261e5c3cc8b83009e268c17b85570f120144015802300520fbc327844b0e6e1ce437c86c703420fb2225c7930f2e1e645c1804f13460bdc2ab81b500e21e545c287890c2618141c48375116e22fc3d287ab0fb61f5c0c1813f13fa06140d48a4f025e2dec29d84c322ae4234223cb75022e2c1a1f7c6170c260e1c1c18241083245520d0c7990f26184c302838306ea15041738b7b02620132028c7930f32013c4d186130c0a0e241ba81ad149e0fbc0978b7b078e150437c87930f2e1e645c1804f13460bdc2ab81b500e21e545c287890082014401881a116e90fbe3c987970f322e0c02789a305ee155c0da8795170a1e2409f83ed0fa21b1c3d288c70ecd0f9e3d5885e8343050c0d087d10daa0f9a1e3c7990f26185c1c48387079a009c1e38b6b01fe2d3c4a38035015a2e621f6c7930f2e1e645c1804f13460bdc2ab81b500e21e545c28c4f027e1b4c36a87d116ea0f9e58387a50697045c3ed818313f90a3e3c987990c2e0e1c1c480ff128e184c302849f095212945b58b4f032e123c22b8412843f1e543c98799170a1e5c5c186d30daa2dd40888b06809f0e1c1c1837d06ea451400780710f321e4c3ca8b8511c61e5c5c1804f001a011402387e5007e008c544867d0a3a293c4a382f5171e312c60d8295033606548958c7b030a27f2027c3890f2a1e4c3cc860506ea018c0d68a4f009e038e4fe8089010e1a82027c1b100c600c403887950f261e645c2879717061e241c383750b660cbc0c187db0f4a200c41180e3155e013c54482f5051e0dac1a5834906862bd40268b3904fa078c157821f03862c1a027c7930f3201540278b4f128e0a441f340e38f2a1e4c3cc8b850b6606c403881830fc2)))) (q (q (ReplayFast.packedGroup 6 0x107430686050b3a108c21087d18fa21aae35686ab00811f463cc80830d4e2b0c58d89d28f9b09c466347cb883a01bc3d48c248f5f249c49e80b112151eb6312861f0f321e5434e47ab8f321e4c5208a3f0d52284a3d4c6250f2a1e4c3ad816d0eb11e9e30e908707711e9656387a1968a1aa459f479b8c9609fa030ca2b126d017e030800100bd1bae375862a8ed71abc21090b111251d7e2f087868e732af48608ae88e6b05140904417897e0ab407f4415882a184420b46f3895a45b2367c4b50b6e186a333c1bd035917ee25e80fc8bef1bb42df87768bb31e5418286e50e81174e1c582bd04d10cbe19787688b9b00543188baa8b9718dc1d545ab8c6e0eba2d3c55b0bca12bc30d4575833e15dc3d687ea8ae300748bc45538726140426f4125a1fa07b2028c12500a10cb63cc87970c860fd4196454991c20e72277c0170241129e134846b0d41127e3168674893b191c84f449b88ae019c04f444b90ea1f32223c3890c2e0e1c85743ef853212ac07243ed8f2e1e4c3208722875b464c006436589b205c2194c01100190bd631782f18c8218aa174c6170c0a124a15dc06514d50a4e1c7801507ee0eaa147c63b0895087e27186ee8343190c20d41978f321e5c3218676812b02544fd89dd02b626d204ac0951452054459b4161859a0aca09fc15b191501463ca879300a104963ca87930c1a18142ce86810eb5046631a869c81c3194c17a809ba24e1ada04ac155029e2932049c63b0c55020e3c989d50f262bbc58d8ac4809f013c48280791245013e03a8077139501161fb8058808347140208083009e0e243c987990c2e18141c38375008a008c01280fd183e06b44a38a4f01560ca2022c37d009e18341c487930f3201144fe80410022020c0c8879511c600340b181651a3a0146340875e8083020c027804101362f9a020c051009e1e4c3cc804513fa1e545c288e30f2e46f407080950de6143c17480410126003204ac7930f3201144fe811723a9024e3c987991346185c1c38389009e04044a3809515124554019809281c31e5c3ca8113022a1bca04dc0510f261e6430b83870712013c0808947010618341be804513fa06444718613177e037460f80690576268c01a8b4f0136000400f846b08261a0c243843d02c2034204dc7930f32185c1c38389009e04044a38083177e18341be804513fa064403482bb134600cc544805111c60e0c006802907da127411c40518f261e6430b83870712013c08089470106184c1c191c5177e014454480330759020e3c98799008a27f43ca8b850f2e2e0c36986d5088d01463c987990c2e0e1c1c4804f0202251c028837d0c1a01144fe91c503221e545c288e30f2e2e0c8a38b070daa2efc5f380dd183e01a4020802b001a007413440518f321e543504045809e1e543c98799170a1e5c5c1861707120e1c1c1837d06ea04640809145128e268c022819700ea2e540198a89238a2f9c36a8b07228e1a82022c7930f2e1e645c1838706ea0df41c18119228a268c17b85570c2e0e240278101128e01143ca8b85065e16cc02886d316ea026c8b88b4f006a020a028c0510c2e013c022860d08d6007c3c987970f322e0c1c3837506fa0e0c08c914513460bdc2ab83890202251c0bc8795170a1e245df87d517ce00d4019864f00e62d3c5448aaf22e20d9409240518c2e013c022860d08d618dc3c987970f322e0c1c3837506fa0e0c0288119228a268c17b8557071204044a38795170a0cbc2d981b30f12184c30286c708961dac46387a510da22dc39a86f90a7a2dec291852717c62edc07085fc82331e543c98799170a0cbc2d98797170600c409f8b75013606844d185570231071e009800c810706cc04141a181361e543c98799170a0cbc2d981b30f12087c0d0409b808a013c3cc87930c2e1834302838906ea052c0d48a4f029e054459c8b7f0b32026c4d1821f238a13fc5f38cd919f611ac2228196827f01143ca87930f322e1419785b30f2e2e0c3c4860d0c0a0e241ba86d30a9e04fc0a581a9149e05445bf859909861d9c46587a710ba13b209fc7930f2e1e645c18795170a1b4c19785b303661e240d0411983660bdc041c143219e05fa022c7930f2e1e645c1811916ea153c3ca8b850da6020c09f806d02960cbc2d981b302f2238c3c4801102fe003408e87db008a011c3d28a890a3a22dc17a87388233020c09f87990f260a3c5bf859100da0144309860d0232471428841a182fe0bc43f041198f321e4c47186130c0a0e241ba8015001a008c01381ad0a76293c5bd812f1346087c287829281071e643c9813f0296020c08c8b7481071e4c3cb879917060e1c1ba837d070645144d182f70aae185c1c4804f0202251c3ca8b85065e16cc0d987890c261b4c041817f0f4a1f743e888b70f4e050c39c885d006a193c2778b4f072a106a08cc7930f320e1c1ba837d070601448a289a30c2e0e240278101128e04fc1478b7f0b2201b447186130c0a046400681c707de00cc5448aff012a199c29d81a116f604bc52743ef8f261e6430b83870712013c08089470c262e54049807522ee065a0e3c7930f320e1c1ba837d070645144d186170712013c08089470c2618145a79155006a02545db853b038e2eba08cc7930f320e1c1ba837d070601448a289a30c2e0e240278101128e04fc1478b7f0b22) (q (ReplayFast.packedGroup 6 0x231c21282af109a1bc445790b519852386015887d80a20e24302837510f9231e3c986250f2a1d642b6875b061a1e643cb846d07820f2c883885f0a3a1aa438588c6914318943c987950eb61d64186831b0492318c65a85c5114232e22e2c4730b8922de86a8cfe9143163c417c1071979204e3c986250f2a020c3ad8bff0fc70c6c12440838106204c322864b0c921f8c0fc8c250f5220ba44ecd0d0a42315a44dc843077920be30286130a821e646798d191a42316c28e8529105e225e540881116951f8e40986490c96191444b8083184a1ea444e81f5116e228444d451d8f2e1e4c020851d0fc619545a948df9896041468348cd8e022a0c4088b4c9137192432586450f321e5c6798d191a42217c687851f113620bc463c70116f122de30986050a81227631380510052223600682b1070e0e0c10181d300224592409c89701060e1c1ba827f111a309432380510c4e1894243802b102610f2446c38706ea09fc44b808300a2189c44e8641116e2c8c3d488c70e42228444648cb9866148465e48998f321e5c44c488d99e6316c44685211a1d231e32087a90c4e0144591838706ea09fc3cb87930e4e144c44648bf8ca61954565488d8f321e5c3e68cf31a32223441788b995e2297432b8ac8916f014431386250c2e181424a843d0b22304c0828bf2913b0dd41c182e7070e0dd413f889c9143189c2c884e0913b184c30287cd1a42150439c489b8f2e1e4c0208b7d0ca62a12417c6250c3e1e643ca86a7077a20ec34d8455118210fc66e882f0fad223668c86250c3e1e643cb87950f26185c309804115f219444468acc91332ba452d865315cd225e645810318b52236446869a8fb709c43ed41c78476090402481c6911b1154208487f8ff2230c405824b04a21a7243ec1a901b121ee43d908a90e321fc30e485f8f321e5c42f8b25161e194c588485f8f321e5c5338a690ca2299242dd0df03d9020e0418d02908f0c3415a40838c2e18141c3837501061904324864704fe1234612885b0c8219243238c2500a2189c3cc8797017e2c8c3d486ab108e21763548a7916d2195c59f483d94f229ec3288a6c8fc71e5c3c9851d1519020e61280830c961f8c41e885d03fe0ad4186919d0b8921763f1864b0c8a216e3d48d19233a213a39cc7970f261ce2427c7990f2e2b6456b8651158d20f6325883c908f1e5c3c9851d16d920f630286130a821e643c98d2119e6467462d8529106f2d943548b6081070e1c1ba827f01051ce639c88370e021bfc55d48378f261e5c39c804d0e062baa412c30d20fd208e42586b1102b230c44640838f2e1e4c30b8605198e348413880830c861234679919d15b22b7438086ff101b43fc0f74083998e09c4690861f0f2e1e541c3838306fa0dd468c8083061a093c40688af0fe221f48458d1d0de2466c15b90d91955204e02880d902d6020a403c65115051f6e86f81ee8fa7220c30e47ad90f618723d4c0510c4e185c309841120ae10622e2c6250c3e1e643ca869b0d3a10fc128856881070e0c1ba8082885f10bc681837d06ea0c74312861f0f321e541c3869b0d3a10fc2e282510496203c434884f08421f4c3cd919c885f09ac1be8375063a014431386250c3e1e643ca83871a061a6c34e843f0b8a1f4c42688af10fa09c466386490fb642ec1348099001a080415a42e98c4e187c00d83aa81070b9c15a40518c4a187c3cc87950f26020c3ac842f01061ea412487930c4a1e543ad830d070e0144054837505061eb43cc879705d232e413a86450c96093c67c8ce1101611ec4618ad715b220f432883b881071eb4041806d1a051f46353892d015a285a215ca950d4e2a4209fca9d137a01d448d408380a202a4312861f0f321e54041842b05d1020e403837d06ea0c741c48051015246041c382830c1a204c0338191102a020c3d58ad5027e2b02041c0830f321f443538aec902b09d402848138f5a340a403c6250c3e1e643ca860d0c0a1674217c42f0d351eb63d680510c4a187c3cc879504a21a6c21f8807100b2014210480788ee0142402c84f10d2203c401c27504951fae18687e58ada1f8623b8425109e21a440787dd84ea093a3dcc38701520dd4141837d063a1ee423b827515811ee620e860d0c0a16741c480a9230209d423b87ab027e2b52028c7b900a21f74034806b0fc632e412487e08fc7185c302864b09191f863ee806b0f72014468147dd8f720144312861f0f321e54605842b88561a6a028c46d0c4a187c3cc87950c2e181420e82e900d21234325869d083a189430f87990f2a094434d843f0842213c434880f049a092c18680510f991f6e690908b1a391ee6312861f0f321e543dc87db0d3a01ac03480630c4a187c3ca8793070e0df412882690fba09243ad8cb9061a192412690bb19fe203483c8cfa8fbb01ac68147db8f72302c312861f0f321e543c9869b085e1d6461247d787c60e6a3dcc6250c3e1e643ca87b90d391f2e11381dc8f73189430f87990f2a1ee4045869a8f730944312861f0f321e543c9869b087e1f2c3dc875b0eb20c342b687d5a23a09323dcc7990c3e1e5431283870d3610fc12883750f7209ac13f824b0c96203c434884f233a10823dcc60d00d218141be8375063a0e240c887990c3e1e54312869b087e094400387d3109223043dc81a901ae036c03e8bee8fa7) (ReplayFast.packedGroup 6 0x111e1c4892d070e0dd404180a905061914491827501050f26355865487130f241b186250712190c2238cc087130f241b180830152014431386250f2a1e4c30b8605092a0e2443f842f0b261d62217c08301520e1c1ba827d04ea20443d58641085e34823d5c7ab198110be3028617010602a424a838306ea1be417388168713020c13a86050c2e02a424a838706ea09f41be842f10020e2418e8641056a0b6448288cd1a4124164828082919b2334663880d19e510be041827506c618943ca8793102210bc3ad875903aa22c6186856d220e32e21e4c64f070e0dd404180a904fa0d8c02886270c2e184c4588275079122c61b1838706ea020c054827d00a2189c31286170c0a24bc24a82751162220a497c64f070e0dd404180a904fa09d41c443c9905e0f241e2800d09ba0e94008841a925b192c32280510c4e185c30984110832239601290f2907b1cbc38746558f3220f432a86570ca62cfa32ac7990f2e2da432a8b408f570d8c312844783aa34621c4c6050c2e020c054849507124604223882f11ca31ec49787aa888f181430b8083015212541c4918100a2189c3098411083200540068447125a220c5098c7b125f0654625492d8712020c05491810f321e4c23d87d118d630ec0ca8a18924f085c0f64923905e3462458c81110ff164421e481795721e5c3c98add0e022b62400c3630c4a1fe63ca87930fc7163c3ac4539912222c21d1c21702490d8e04180a90c4a1e543c9838706ea14e43258647050a1f8c289827506c608341d18739198a07ac3fc88c31016445c186875b1a410e8e29c86470c960e0c1ba82e686c7020c29c864b04ea1f8c0548375070e0a14323864300a2189c31288170746200468b888308ee33fc21e880706c5200629c86430c96191c04180a906ea0e1c14287e304ea205c40083a38f2e1e4c6608cc51106248c43f4363902e020c29c864b04ea02a41ba8387050a191c32180510c4e189430f87990f2a185c309837d198e200468b882f0792220c23b8cff087200348c983a30836004c1b148838f321e5c52c8ad90ca62b5a400c817010614e432582750fc6144c0548375070e0a143cb87930e720b6486b88011042220c466892315f21bf430e49238f321e5c37f86a715e123363cb879315ba1bfc56c487f80822be43298a62902f020c29c864b04ea1f8c28980a906ea0e1c14286470c8618943ca8793078220bc6608d170e720b640f787f91186202c88b830d102d1f8e29c864b070e190c028862707061ea43f148078b2a09223f1c0830a7209d432386130c0a14f404180a90c960dd41c382850c8618943ca8793113233043f18d188f5308ec12080130b8b009c006453990fe19243d4838710fe0dd404180a90506184c30286490a72185c24a85c5100e07e4355847b0e7233c2403c6050c4a189c30b8083015221fc24a80510c26192429c838706ea0a0c2e288110872191447288070832233448dc0250019239623d8ce8909b21345b248cd8c2e184c1d18410905f1e5c417483d8f321e5c41e48cb8b2a1d6245fcce91a2e147c683487f8c26181429d808310fe09d40548375070e0a143028617092a190431287970f2a1e4c39382d911ca22fc0f787f91186202c465875b119a241623d8cf2919b1e643cb8ad715b233cc68c86511139232e041830d222d22fe4658cb490ff18943ca879310fe331469087e38fc61d6a417c82f117e297c3288a5490ff184c3028539010602a4312861f0f321e541c3837504fa09d439c82d9120a233443f90d6920b181430b808301521254472c7990f262b4c57386a715d5233665a851f1979201e3cb88071199238e1de88e1a10a202a44bc6250c3e1e643ca838706fa09a422e869a902311dc23d8ce0900f1e5c44b8811100d233644b8b4d0ca629ba463d1e1039922e61de86af10be20fa450c02103b91e963cc87930f49227684181ee911b204c41f485f915e223a3f6c8c10fda072242ed061106120de8d5839e905f1e643cb88b8902722bc44786b08f531ea44718cf08f53231c44e47a196da2b643548b688b8b1e643c9883715a5020e3c986250f2a020c3ad85c50c920c6c1248bff0c82192432387a10f2618943ca875b063609246318649105d1e863c986250f2a1d6c18d8249196a33043ac856d061a014431387990f2e185c302858f091a32e459187a908e6147442e91068b8b020c409864b0f421712426cb170e022d8a3d0c64b0c2618143d08539005219143cb87a9109a228444681ff03ea147442f870b11992236325888d03f2238446388e399ca148c61d48e18a3a22643548896918f147c2948c46912f1e6444b488d8c4e014444648a18f2618943ca875b06361914683810718f521363c986250f2a1d6c18d8c830f42041c68647a18f2618943ca875b0636192c32287590ada0c3430b86050b1e12343d487a1109a09ac0ff81f510fa147442f870720fd21f667c8369220d2136014887c8f43185c30287930c4a1e543ac858f091a15b43ad830d00a21e6467f8d1721aa33c487887a1220d17163c986250f2a1d6c18d8759180e2fdc2e28c0b0b1e041c60945c58f2618943ca875b061a1712409c7930c4a1e54041875b070e0dd4409827f11420c6c1248c63198a20bc3c986250f2a1d6c18d82490c8633043ac856d00a2189c30f87970b1e32e459188e108da))) (q (ReplayFast.packedGroup 6 0x13825c0c57b0b0a186a5bfc55b09b92df600d83aa96f70b6c24b4b7989ee137a5bbc4fd09b92dd62b684e0958741dc30e879d04da2b0a5b8c4cb073d2dbe076809c96db041475f4b6b87ba0f5a5b4cb3d00a12d9e30e847511352d963de807e96c30c6c4604b5b820e3cc25acc01f07552a0683b879d15012d4e0828e46969f041476b4b4d8aba14f25a5c1051c992d260828ef4968b08b4103418982e206ec0c4861a967f1d0433e4b3b8c5e18aa59cc083101d285e83b8a1710f12cde3d1824a965700541fb9162964b0bdc4154b2187e20f5a58dc64307ea0f5a58cd077162f41f48704b1584260722589cb3d160d2c4613a906a961f00544a44b09895a0eaa57ac64315e92c1e23983bc960b00ac7234b03820a3b52580c26f15fb0b6c0f74afba0c6092a3f4c311033e1fa440e4af587ea0f622bac30d0ae92bbe59e83ba95db19e433a83090aba1d02575c1051da52ba61c686310c552b9e008805c95ab428c2104acf842e4372565d07d04952b1e10990dc958b0c3416c82b495870e7c2658422957b09bc1254abb87d20eea55bc2d9041a0822559c3eb1ad52ac611381d8955f1cbc36f4aa588ea42a42104aa1862a0aca464c63f11912a5625c80fe952315ac09042d385a60782546c1051d952a26186824c950b0d640d64a8189a2109253ec0dd00f929ee15b86f494f315b44604a6987ca0eea533c2cd11a9257e4af83d694cb04146ab4a5f843a072252dc2d9233d2946289846d07b5293e0838f36949b09340e68a41861a229250bd07d2192285a51fc06521a128c6105820904d6083412590ed039128a63f9880f142d28663d18a178392092c4ffc20d04d6081a4fec06500360e340064093871a024a4fdc72f13e71eb4455870e93e3041c4f0c1051d81277616482b093af0b6438749d5861a093a4e9c1071e59257e236842091ab0c6c15948c980420782461c42107ba10fc1d548c180ca06140ba48bb87ee009c02c48af85f20b9a452c2b70565228e86482b3113f0adc0e648918ae642da443c4750779174e0c28017024515d62b68762852f06c42ba40e1852e03820d9c3390ba505f60d9817c8b470d142d147d18d5a1f4243fc06922cd21d64af916a90d3012487c482d80da21fa39ac0110e690cbe3c6832e90430c0489f46738f2e19ca39bc78f0e6d06060d9818082ff06cc0bf477f8f161dfa074c1b701d103960db80e48d6f1e4435b4143836a050a09ec1b5027905060da81408ecf1e343b347698f1a1da240fc82d103d1fa643a87e88f6f20843db47bd90d21ef23dac8690f69215644f885490c322ec430486591922192429c8c910a5218e46a8862910b224445247bb915e1eea440c8c3110d1ece46187b290df2304451486d9182221230ec8810c3917f643785fc90d721b42fe482990d617f21b5c82906d5209e413836a93970e3485c419f8362067a073c1b701cd111e34284468ccf17a433346f38bbe1bca3afc7930ebd17de3ca85f6937b1e5c8a945fb837e17ea24dc01b0935172e1c685ca8b570e342d543ef836e0fba46ec79111b926d600c91a4934b0e348ec49a3871a45ba0b2c1bb02c9267e180918c933b12d48b84949871a453a167c01d059d04060df810081f706fc07d40ff837e03fa1d5c38d075503f60df80fc832306ec0c84439872210e20d6c1b9035906a60dc81a88d7f1e6435f43a9871a0ea21d7c38d075d13761c984dc89b70e4c26d43a7871a0e9a1ecc38f07b10f561c783d487af0e3c1eb44df8726137a21ac391086910f61c8843c886f0e4421b443b872210ea4a3c68321b51d163cb87448f0f1e4c3c347438f2e1d0a3a0c7970e811cfe3cb873e834f06e40d341ab837206aa3c2c7930f091e0e3c987828eef1e543bb4417837e105a2e6c38d0b9921de3b2876090570dac2fe8877105525161b5882d1055250e01583da911f018c07580a0892f08540f644918c3a41a44474287892e180c248428185020dc4143493b89c60e7249bca3900921e643cb867716b6423a498c195142524be3ca87930eb124b61dc8923a10a1fba482ccff0a3e33d2466d1e10391225e84084250ada225c270c39309c1213600a8418809b01343cb87931099232e3cb879300822db43288b44916320442398c0a912f144c844487d86ce0eea40bd0a7084920061f187c58e660ee23e1c36707351eae16c82b08f5301243154655801e4652223c7950f26232a217c0490f2e1e4c309860520e50e261f1836389ca0e72142c3e3073107ee16c85131019074e05b81cf90421f120e3d12f03dd020e43487c280a314a41de40498712014431383870706012432281fb03f2003415881d30022090a024c38900a2189c1c383830092190c3d440498106012440888011209012604182750c0a185c054849506ea0e1c14283630712014431386250706012443f81cf085e193c0e3884e839f18943ca879306361d6a024c7950c4a187c3cc869d06fa0dd40418275088e0c7415986050c2e02a424a83890092193c21781cf112d111e1b186250f2a1e4c3ad875903aa20044584049810602a41ba8387050a0e2402886270c3e0e0c11d82412176073c0e88ab3001a344c024884e809b1e5c3c98447217e0132223c6ff0e162c621c4c3890c96181430b80830152125432286250f2a1e4c49684470eb61d64400830d0ada204432a827510f9) (q (ReplayFast.packedGroup 6 0x1aa45ab8aab8f320e1c1be8bc704ea09c46128cc720ce089c5f78269195a095c5554b578c6e0e3402490949647042431b838d009242546794af199e62b263cc87950d021a6c34e843f04a22f941254a738d561e643cb879315e21a9c57c41098c2e181412c848d0c26104437e810919f233841f18cce8213184c30b84110c0a096424686fd018a1e643cb879514e610fc350825116ae11cc0848cd7088a3464564868120ce1a6c5dd863504962b6c56c8d1320fa1b2483b41098c26185c208860504b2123437e80c50792213c0848b2317752d5e30986170822181412c848d0dfa03146748ccb16ae213c22284771592419c6034a738c26185c208860504b2123437e80c50f2a1e4c5d1868114e6419c5dd8be5191f093c186875a97cb1e543c9880f2162108c5dfc56d0eb12eee30986170822181412c848d0dfa183413a8b5718060f8c60d4a738c2e181412c848d0f321e54306846b14e62e9e31c869a974733cc66e83e31a312d5e30986170822181412c848d19d20f2437e80c504ea04246038b23844e419c253421f843e0e7254bc7970f2a4732253c7990f2a185c306838706fa129a12cc9470946096452b863914e229ce1be838704d2184c30b84110f321e4c37e8ac91646095c215ca7308562a5a591c38707060df41ba8ca522a20f8c64a4ac9870e0e0c1be837517ca2f741f18bd894e71aac3cc879315561aa45564a718d06019c22e843894af1a0c3e3c3910f511e96012820687930f2441746fd8f321e4c3d286ab15921a9c56644a3928e1a0c02487990f2e1e5430b8613070e0df431686750d3a1a6c33b841308ba08d413442598c0a185c24a846d128e1a0c3cc87950f260e1c1be84a304b2083452b86390c6a1f1c13486a1084e1d6467986fd1a31233612b88cc8dfb1bf466e47c780d60e443e346fd87c601243cb8793073620c48428881076a197c289872314e21bf48d64a71873620e45e78ca91a3646b436681ca94af251c12c86050c2e1254035868307221e643ca838706fa1a7434d845d04d2074400680291645251e31b894684b3128c0248a73040e096453880bf174e295a538c6130c2e10443cc882f0a3a04245384a6187c62e8a12cc6830c0a185c24a8613082229cc53084a30092081c2368259174d29863cc8795070e0df4350869b0c7209a45ab8a60974f1a0c3ca8793084e1d6468c42598c26185c208882f0212096404b8ba38f860ee2539c6130c2e104430284950d060e440248029004603145398ba314eb18e43154a738f321e4c5398a5514ea29c63548a708947181430b849500d61a0c1c887990f2a184c1c3837d087e1a8434d86390c6e09a420884a30f8e2d5c5308029004629cc5d14a618092081c5d18a6114e52e8e6478ca504e220ba5abc04901d603041038a731746323c10b8ca494e729cc5dd8215174d29ce109821d1981128e3cc8795087e1a841c3837d0722107403586830d3618e413487c70946023c89444a380e2184c30b84110152128c062802314c3003c02d47c7870e2d5a251c7990f2a29c45398915094616bc1f7844910a61f1a1d6cd13071e07043cc8795087e1a84024838706fa0834530821d19862efc0168207075a46c40638b5504d146c6024802d2362081a8d9c38f00190eb6106804903822984661802d040e0e3c1c3837507ae0eb414151b1870e0dd414151a58d0610e21d6c1c1234a2f9c03183aca34f18b40cb51a58f321e5421f86a1070e0df40388268a31b0bfc3a1518b800e000c07e80fb055201728c4c191067604828c3c5c1230b0cd40c851818b6a16728bfc021075545e6310862507fa0f642ae8674a2ef00b410551718ac215641e94c039802300c30d465b8e5e196a8b7c3dd0cf145b600e81dca2d70acc1589065861a0b64832516781b203448b2c29f02014576396870ea2af0c342b451558a3e0ef28a9c51f160d453e23984208f3f1e7c41f5145989631241c5513f84e243725fbc4e317ed31be1378c6ea25f0b24159512b8a26449e27184dc9c430f94710511d8b26138287ccf3f21e7040c77250f1a1b6370c874c3932329436e1c9918ea1ab06a406c50d186720a6c1c54be397c62f841c54c7798ee31cc1c550cf8e5e197a866c56d0845430e27286e08dbb1cbc36e4c6fa0ee1eb483e90610496094463781dca183008431f907d0f3a092c210825108da07841eb8301217f0fdc12048c3a0ee18743ce884311851ff629c87fca14f19148534d3b9cbe0f9469d50bb85b207b285cc3e51ae142be28f83baa15312c41eb50a78452081a84fc2511511423e16582b0a11b05e403f508b85661d3437b508787ba144c1ec507984e207bc562824e966f2cdc428507580c629aa839c61f07ad41a632183d6a0b711cc678c42519cb15b42708cb18a262c1a587c40b161d322e0818ed6814f040c76a40a3814e000c0514c8389be13742968b8098d71d843ad835b0ebd318e72f8c578206392a623c1031e9d30ee0818ef498670bfc3a04c13884a2fde2b684de97e713e426f4bb79e6a2ebe0818eda97570f741068998918711d44614b9f8f3e1fc25ccc2d90e192e5600a843f07512e460818f189187230c1dc415b82b602da5c7d0770c3a1e7413684230ada137c271839e852f174414b4b8d8c620fd41d54b8b8b26137a5c2c4fb09bd257e1ee895e96eb144c5ba4b838bce) (ReplayFast.packedGroup 6 0xefc39188990dfe34824dac04119ba24146568d03009a01243cc8795070e0e0c0168207041a090c53986351a3a29dc30e8879142e09b48648251039626d43504a778d821b0c690849d1a1d29ce0208905094e0124026802d040e083466e8cad1a060e3c3cc87950c56294c539843f0d4209440e487f120fa092c13a9093184929ce0208cdd120a32b468184a7009a29dc41988390f3a2f3c21081cb152e29cc3668d1c94ef012430b860507360f741eb90930925294e024804d005a081c10687990f2a187443c8a1704da432412881cb152e1a8468e89b5887e075c1cf86d714e52416020804d071e01243cc87950c7218ac3408cdd1a06213c30e87d304da44045298d19120a00b41038227178e0fac1cd843f088a1a841328bee920b013431c838f009218ac340884f00821f4c8808a53120a41f468187990f2a185c30683870706331c138824b04a21a844da843f08d6077463781d704823094236906694a7065c51c820d198e28fe13881ea920b01341c780490c7218ac3409077109f22c4690849d1a1e1b0c42746ab8f321e5483e879d084a108c35587cc91631b04427d19b1a391f3612586b584a21ad2047c617070e023c25380130201023e3cc8795011d07463cc87950c2e184c306846b094e0744350408f811e02443504739a3560e72380d0b7101d0106026838f0c6e01243158681065a34640268049109e1e5c3c98725071e18dc31586811a420134024884f22ee0e3c31b862b0d020cb41c383830e721f340208d1d198e466c656823b042a2a1c3808a528f9b213c024804d22ee0e3c31b862b0d021f3239cc049009a45dc1c786370c561a0439786c1116200ac3d0804922ee0cb41c383830f9a1ce41df8d0320ee20bc11d90c1087e45fa465d0870cbd1e8653987990f2e1e4c3d048b194e61e5c30b8605092610ac56c484f809a0e3c31b80490c561a044278869893a343c0828c5a909f0b64427804d071e18dc024862b0d021e643cb87951a3a3484378828f23360adc6878cad0d8a231c12882570d42119c5f7484f809a0e3c31b80490c561a041968d191a0601341c78637009218ac34087990f2a0e1c1c1837d06ea3484360872f0fa621c443c8a73179e1e8c29c886d03ae1c3421f86a1052609445e3824b14be1aa4655865907ba45fa328c70d0a7221c2020c32d0f2e1e4c57c8041070e0e0c329865114c642fc566451d8f321e5c28e86a916e629fc32b8b469023341c2728d128fdb1e643c98ae515be1a9c56847b9809201ac24380d314ee0f5a36acae115c61b5455a47b784ea307a0e8c1d10026469c20d46d3a35e072212cc7ad1102197a084c0690351025e15890612175014e12b87ec809b014c316879900921e5c33a83dd04b2185c302848d0f2a0e1c1be8109009a025c51c82690d420fb421f86d30dfb11cc0fb46d3992a095c5ee41f7a206108204bc0530c5a1e6402487970cea042433b820d07ba1b4c04b81f704e21e643ca83b9107e1e74210843f0d361a0466341f7812e014c316879900921e5c33b820d0212013412c81f70da621a45918cc6812f014c084804d04b207dc04b8b2319e51b4e3cc87950d5611cc65a81eb0ff641f412582510d3a1a048ce442b84ea09c45ff41f78f2e1e64024862d0cee19d430b8613082608d4253404d82121e5c3cc804900a618b433b820d0cea0f7412c86170c0a12343ca804d03ee08d4833840b085609c40f586fd0ffe1fdc6658c07192a09b48648811073a2a5c5648adb15b21b4c68e442b80a618b43cc80490f2e19d433b804d03ee185c3028259091a419c0848bff04ea2b2466341f78f321e5430b8613070e0e0c209823908ce0994350404d82121e5c3cc804900a618b433b82590f2a24dc233869b0d021e2467986170c0a123402487970f26184c239842b13fa07dc3928541009a3482215c7b9184904263cb87990092014c3168677041a19d41ee86170c0a0964246838706fa3384084842b04d2213c355827504e2302c65c9067005207a45d980db00760ee43db8844909f0df412c805302120e1c215826904a233843cb8799009218b433a83dd0c2e181424686fd197224dc3c488b10772238412547898052272a37ec7970f32012433b83870706078c434823920ce22c2215c25900a61e6431687950dfa1a721f6c7990f2610aa084cce10f2e1e64024862d0cee083433a83dd0f2a185c3098a39046a32e4209827103d61ffc3fd884320fa0eec28981090d420e841f684dd12090426128824a80a70124084838d0c6e18ac12c80530dfb1a0468146b5887e1a82029c10900a61aac591919c80a7042431b838d009242540294323844e1e92029c05304e2185c3028259091a184c42786fd0832012419187a5198d0c8e30b860504b21234138827500621e4c1c3837d1556309466386a920ce089c5f78269195a095c55640538212185c309860504b2123442786fd0832005401887990f2e1e543c9878915ba2b5c56d8ad91196220c35a8aff00a601544948983036e0bdc2ab8b23147e2b04191834506d605a40a14a3f871a0df41ba830d063a093c0b1880f139e28fc8588bef00ea1082591c6371591232e08486371775213e084863704b2185c302848d07ba2c8c23988cb109e2eee5648d18919704244658b571a31232e30b860504b21234591847307ba04241e483e91196))))) (q (q (q (ReplayFast.packedGroup 6 0x3374377883d09c60e74141883904da2f3c30e88b1195a129c54b9093043a2f1a353c0bf1a420754020826b0f321e54360872f20ee1eb483e88811156092c32f865904a20834350843f03ae14743538b98817f075432780bf0f261e54340875b061a201a215c26b20fd02fe340804104d601243ca8793070e0dd43ad8759061a15b405f8d0d072618ac31b842f220e11b4215919107ae0a0c8c980630f6d02fe3c987950d021d643ad804d0c1a181441286c10f261e5434087590ada1d6c186804104d601241c98a75107a329c3158637049e441c66c880f101209b486480bf08e633b241ec393009220420eac04d009233fc681868103aa1b143608cf519f620d61c988118c6a18aa0eac04d1022333c681868119fe010413580490f321e543c9883519ea0e4c0ea875b14ea32e41868c990c5618d467d872f107a09b41cd839d087e138c35084dd04a2144c123880b101222ac864870f039a220e16c8869856e0ac241ec72f061a0134020826b0092203c44488a71166197c106821d1766009410482d90e1e144c12384dd0386138c5574835809a1a043ca87930c1a1814261882f8eb61d64412c31b0b3120460268b571a05201e836911900811fe621f82510fc72cdc21047c78f321e5435083a123a91ee687a804083a3184c30b8411009a464c0e847b7871e464400647a9804e2d5228ec049070e0dd4141827f00520822251c7990f2a18e4594442f809a1e643ca86170c1a11ac5d384a6875b18dc3cc8795070e0df4350917f0b96006c13440bf8f321e541cd843f075a02fc35043998f321e5435091d5087e138c1cc442b916e01360c1842f009a34820c1c041030643d2026c51d085e01241c88683128e013421586130c2e128c20887a9174629d465687990f2e1e54360872f10f22d44850839b073a10fc36c86a104a2231a217c683009a10ac3fc87b70d821b0c2178d0c8f6f1a0c020826b0f2a1e4c412875a8f531e543c98d190ff2341c361887110ae1ea45df83c88f5301243cb87930a261c8c45f47a184a241aa386c3e30f4d1b56106805a8a3b251c341851d19b910ae4a3842b19ba251c21586830a3b24bc2ca858f18ce041c6694447832a02da215ca570c7218b402680410d0646444a3839104d6012430b86130c0a0e1c1ba828300d6121c53883d707b610e421e83dd0836144c21f856d073620cc41a907d10ae0f24215882d0352003402580d088570e1c1c1837d06ea32845f183ed84ae092a124c20d017f09440e4404d809a1a0c31a87c6809b01243cb87931a3a013468d8725088e09241728cc2809b1a0c28e894719b201041c38375050601ac02684a319da344c1f180bf08da1e9a05fc94719b21a0c21e84390b1e10fc684839b0d8a46aa026c06b0d06121c21e85950b1e31fc0838d0880831e543c9804d00821a0c3d480bf0c6a10ac68d851d20ee41f41f684870f6e323c68e43ed817e1ea431a8049009a0e3c020868314ea329c1c3837d14e209a41f68be68a3b1e543c986c51a3a1f8c684442b893a34240828c4e817f10ac02680bf0f5218b468b849d11bd10ae02680410d0602fc21587950f261b0c53b87590b1e201c3d08d0c885720440268041128e02fc215804910f24324850870d118e297c0e482b7041a085428e8bc30f4a331228ec6c70c26183424e85110f42139436a839d07ba14723d0c18319791c36408804d0082251c05f842b0f321e541c3838306fa0dd412882570d4210fc22e839f17d6139424e8be28857336c24e8cd3020a30da05fc6c100820134024887910e221b429c882f017e1cbc3d08487085600b48bb820705b2083438686a90cb502fe3d4862d008201340248275017e306c0168207090e29c43dc482f8f521b043e987a30c5a0104341882f10790fb612b83ec907b1e543c98c8f1a3120be36088110fa61e8c02087990f2a1cbc3d0882f0496094412b86a108ba2fba417c7950f2e2bdc40886c70082251c34187990f26184c30687590b1e109c28886a115c2094436c88c690231ea43168049009a0e3c020868314ea1e543c9838707060df41ba881119521b043e987a3194a1cbc3d0848717f609d4127830d0eb632aa3d4c0410d0601341c787a890230124026838f00821a0c53a849d1942041461547ed8d8220f237fc27703d5023e1c7808e8dab1e5c3ca86d48d57216413684e50792421c1ce43c98d86139426b4197804e0f62047c02706510106026838f0092185c309860d0c0a0e1c1c18041120a065c34086ff0d5620bc11c91a7083618ac31a8511011e124c21583c90fda204466b408f920a013402087930f2a065c340875b0eb2183430286ab0b3205ac2538065071e00ac067808f232920be3c98795032e1a043ac860d0c0a1aac2cc8041120a129c026838f004e1952355c6ff0f261e540cb86810eb215b4026838f009212740ea8cc519721aac31590770c6a1b0466146ff8f261e540cb86810eb21d6c0208905094e01341c780490c2e18343028387070600b48bb82070c5618b4121800f232a1664157800d00c6124c1eb83db00aa136409041978082241402680490f321e5c1c3838319ba340c65686ff0c5a065c33a8401047220bc4348d20905f294c36086c51a3a42f468746ff920a32b402680490f321e5c3c98387070634644da8cc7047609c410a882f14ba2a1c53186a71106) (q (ReplayFast.packedGroup 6 0x2bfe2ad86ce95f311dc2124af785fe20443a24af18b6e11aa572c45307e6186a571c2fb15912b861ac8adf8bd206b256ec47715b71094568c7bf016d2b361a981ac95930a8c199838a958306fc0de80250026089c02b4ab7803a06ec0de90b2956b005c08e4aad887e0e7a555c01f02392a8e0dd81bd0239170e34e869f067a170c3bb4a9d953612c435f848d050e0ab42f680ce953712c415086be952f210c4444a878c960f5a53fc6250c3e1a8c34e84b70d7d29de008863709fe26948b184dd09be10242ee86ce94e717a40d34a638ab229762f2861a94af163c21d4a5386a6178c0b581a88e07418484283bb0e0607b2528c719186528962ae8742817f156405f49bf8a0214f2339c33906660aca184c3090ce517e62d985f90ed1042606b80d30bd20d64084491d88aa469247ec8fd00ea01e448e48fd937e01dc47e4399842e197c1cc81ec8cd719ac5124a39831628c600b811a8cef189c3118676942f051c2048058941b163c26f4a0788ce2df24fcc5c109bd27962db85bd09bd26d6052809f054a03fa4cfc609031a251e27d8937824604741819136925f1a048a04041808243420c4c041031124160208c8291bf01045c046cf80821b3a2d3c0410b4d06ce02081b2917f01048af48b7808245d2410c041104122c6020917a8c37010430d438b80820e2a453c43f08da10e23c9c7931495124624886b091332e7c0e6488f873e09b4453484f856e46a241ec4e3056e20be5ae839c904b0b643ed4807890e10f23fcc5db069a45f23efc9e5146e053c59647cd953a27040a78a0882ab269c5068155140d1f2e26c85988f8f02b405587e287df03ac02c418183020fbc88687de8f732204455865f156e1c3a3d0c21703d51e6683b861d0f3a21642128a5109ad1e5e00790e88f2b418486b4793966a053c4fc4701801e223a364c4210d6b42c43f946a7a3c2072a352c44503ad185e380824c8c272a8c2fe460d84da0e72302c065030a0292253c39f087e0292251c20d04d61e9224fd0df21ad127601190da885f084c09243b5832a0eb61278b39016d0e1e04881008707188c8e4437d80ce115c21c437588ea07da1b4c43f03ed0cb628983b4851f13fc26e41d5805a0f620e8c6c113f5060e40a86ae818b004c3e540bf89b214f2026c86f10f1012628791628083013402087950f26340c340875b00820134681831b187d0106062818308da0e3c05f83dd008209ac02481d50c6e0eb421f84670c561a040e887e3195a095c5f741d183aa0104062838f2322060c30b804d0c0a124c06381d0843f004402d41f3842a07aa0eac041018a46440c18617009a181424980c7071e00340ea8017094d07560f98681018a060c23681d483e7128c21741d5909e0a3a0c1c0bf07ba0104024919107ad03160c180bf00820e1c1ba81d50c42188c31b80c5085e003c58e41d5808209ac5788473008209ac3cc87950706060c05f83dd0d02075434483ad1745075634087b9030602fc026804104d61e643ca86170c1a1a8421f87e303e611ac5f7825703aa00840ee82271a320fa45e341f380820e1c1ba8283030602fc2339093018907563408cac83a300840064183817e0f7402487990f2e127a05fc0410f321e541c3837d06ea060c31b80bf03a21a7434d846704d228e413f41d1809a1a04681879700921e4c3cc81830c6e02fc33b8041070e0cb41ba827f03e21c9434081d11a3a34848ce861283a3060c05f86370f3201243cb8675081619dc020838706ea1f1c352899f228e07cc4e58282817f02fc0e88041070e0dd414180690d69074602680bf19f207441b486a7107e0ee467441d183060e3402091910695060e05f804100920e1c1ba818303aa0e3c8c8821f08da0f5c14181d10d92344c24e87a100c646ca3d0c04d008209ac3cc87950c2e183423587a10d411b260068041070e0dd4141804d00c6129c54d842e843f087c02680bf030633e40ea8d13093a0a3a10fc04d017e060c67c86a71066335c3cb87950c6a087a35acc7b0206312a353c04104d61e643ca907d0f3a092c35a8420893b1b043618d17093a341a0eac04d0c2e181424681d48c271b0414741d5817e060c1b481d50c6a344c67486130c2e10443cb879516822d0c36487a686d301341b441d5817e060c0268cf9008209ac3cc879503aa0e0e34e87f90d3507560c180bf165d060e020838706ea18b40c1893704fd060e0c1843f0f2e1e64024862d0cee01043dc81f1147246443ca81d5192628c4128869d0d0233720eac7970f32012431686770f7228e4106879503aa094434e868107060e6c41c826d179e2a5c35347b78d821872353cd1d14ee18721c1c38707060df41ba8caa83ab0104135910b0495060e3cb8799009218b433b87b9147208343ca86a10d360944340804104d60e1c1c1837d06ea092c40490c9039232aa05fc183009a1e543c9860d0c0a02fc26181d50d0220ba291c49307ad147688781ea87334404445428f808209ac3cc87950fa6075c3d187cc83ab02fc69086c50082075468e872f0f5a2204455865f041a147416c8c5b0a461fb20eac0bf03aa01041c3837504fe0a0c0148d210d8a130c302826b00921e643ca86130fa621e43d190a1049609443508399087e337429e81d70f8e0f648ce40bf809a01043cb8795070e0dd405f8d211a1e1a9c68e8635051e) (ReplayFast.packedGroup 6 0x1114632863718ee26dc488841f138e09a48bf83f508e631a24dbc63704a2095c34f8c5d00420774338917e922310fc2e68b9d18c201c41c081bf03760dec1c28b1718ba09a411c8213136e01d44884b178c6e45fc1ee83f518d20ee458b883e98ef1c7c3e987a321c606e40dd81731a0611146328637087e1a0430c838518ed271e0df81bb124201d44e34c778d7e1a7a38fc1b9037605cc6818cab18fa1a041c0837b070a0dcc36086c30ec6320438f8c769a0f14dc2704d03837206ec0b98c8699ff0e141b9828299f718641c283730d7e191413f4b258aae2c9267cc68319eb019c22e843a99e713f426f4ced89be31da674c6070c32124a670c06700d62f3406e8bf499bb2adc62e4cdb84d6033a402c4771009336606a8bf4861305a42aa8cd885e718540dc82f305de280c50d86e90611235e30a83810372235c468877f0df21d0436386e319b51c4e30383730e261e1a3b3c1b90376053c38a8095037e243c25583210c2a06bc2ec8c330b66292c3ae86c71a3e1d9c467877b10e51c5630383730e2a1e1a66dc7671495336601a81429367055c4d9471f856a1c7c2704a498bfa218429549f793ee053c52445b3829e16cc5254959837206ec0de896b029e256266bc2e50569334e18982b2999f106c25d84b50d41332e12b81c8970332e45c04cc78c4e008c8c74aef87c62bba662c2750d5d330e2dd8190998317a40d44509860a1ba43a245038a06142430d4cbd88aa10ea56dc47704ee2b6a65cc3d9095e0f6a65ac33f053609a2399c6810ec50ede39983b6995b10ec256843c99571a043b6876099531ddc19b82c30565329e00a83a8994b22043f74ca189621afa64cc3f7032d32562728aae992716442704c8f85660be415a41a18c02180c1ed81a107a92b8e1a781e115c64702641c3f322c5298e25689e509c2298c26f4c7f86320b8c15a4c37801e4242601c91d0bbe10ea5f4c64115d12f56013801100b104ee30786190c0e18546018071001e106c5cb83eb027509ce0df81bd001e09cc02c4a3b837e06e41c2837301aa0344014827e92cf06e40de8967026228ea5e9c3dd041a19ea59ac1bf037244524bac975025e28024d5c9ab19c52a660df81b9142300ac24380d084e7009c30a81bf0c3206f4208827300bd26ae2c88c688a3b084c28e8b14932b443c0e4499387ca263e109899892a331a41f28b9c91e3005c04f47d987ca04ea193cb9b042630a214ac73b0de105fe0bf819f098a1f62139c381070a090c012823a8277005c09d4219837e06e448481bd024e23c20f3c20902fb185430386490c96150209dc1bf03720c9c48481bb1356079c5ea8a1d04320a5450081f11422000400180cf17920a340088b93179604ec081827302f90c9e10c812717950a560df81bd041a00cc02f8b92843306ec0de895103ce2f540de8987037e23c40dc8963190626040ff899300021854303837317960b945f482950a8202fc5438219166a0d344ca4295837a26441ec852917b508660df81bd11e2079c5ea89870372258c641898103e225d414a805f17260e040dd837b070a0dcc00e811f17a60abc10c898f029e05f600e8b87000606e40dd837b070a2f340be816f064e0cac157826915312f560f380010c2a181c0df81b9037a0b645e58bd5041a017c1048b930c92192c5f4854117b614a461b803313212f5600e8bd500222e4a5eac01f17ae0dcc1c2838106f62f4c5e58bd518f71ecc094803c97ab06ec0de87ef1062323a0f3c01f17ae0e040df81b906f60e141b981bd17aa31fc02f8b93003a2f4c1098915140225d46418c9318f6079a649c1bb037a1ffc3fb826d2192323e1ce81cb09c60adc08f4c838002000c0df81b91905264e0de81b912c6000c0dd8171132605445e64c8384d602ac0678bc898ff0e041c2801d002208e263dc12d179531be0558bc898cf0fac1f18bac98b70bf410440c38966030a627c30105f208225f7c3eb0e5e0e745f7865e8f97006413281e08ae30b242b840d78b6a17743e540d581aa001c06b4c4b86260e2a61fc401004e0f5a61bc90d025a23d2615ccb705b630f2612c2b10a870cc415a447980ba015c2ad84bd0c35050623d90d281cf0bdc2ab814108f2039a29fc5430c0214fa60fc38d071e180c3008410983717bc0d641ab835644cc15a41ab86b22b840d585e309c10ba622b82e898171894603c20b04120ac415a8351053a0c04163838a97ff15842ac83d88b3f192c016859f0b3a177c29983da84c317fc305849284bb098c12e838a84b7096c130838a97f70d6c2f3871f0f0d17de19e85f697df09b44444beb80d6121c21c4be796a242a435f4be58c9600b454383db0ab6106a54dc2a115362d445434bdd8c8a19e25e3c6490c552f0e2598bbf8bbe12525ddc01908ba09940504bb3844e004c01286330c8a429c0ef80c5174f08241ab82f900812e8e41f83b897331e1c3b14b8188360f625bec35b0f09030e14f80c301f92bfe2ee8afe96e711141cd4b5d888a2b5656a839e96af138426f85590a812a1e0168a8696ab037401d4b5189761afa19cc013044e0ce25a3c5bd0c350ce60ee833903bd2d0e114864503ba00041044b41805a0f6a59cc4ad09252ac60098ab0966f17ac3c24b358bd61e1a597c7790ec52cb63259176952f2a5c32f4b298bbe17942704b238b1e138258ec2310f49))) (q (ReplayFast.packedGroup 6 0x10ea5c3c2150ff92d0e2718017024606145a0ce57020639aa599c2db0fa6440408181ed042608546a48e67001e009c87849d78e5e21c430e853904da065c28989d705612c9610a90ce962f0e74851842495ef041c7354ae584a2285e35986a08ffb0b6c0f687fd0fd9243e271890e91a3234450b8eac91a3138c27288d095c7040c7324a47948e10ea42bc1031c99135e3108871106e215c21f84d70ada26da557c55f09dd2a661f183ba9513114421c4367873a0d9c8574a6387ca22f252bc1051cad294600b81231c8e06140818e5a9497163c3458a4794c610f23fcc621108609b43fc4a4395ee158c26e4a3d8b6a186a51bce99042a1f4c41b8bcf087e072412886050fbd065e30f832f073a34fc1ee819691a3005c091818511a128be89b811a944f041c7344a23804e10041ec4a1b89ca285e0828e54942b041c0828e44942314dc26e4a0783961b5c32f4a0390ba0e724fbc0170246393c0c289f58206398a4edca89056520b62718e49002e048c0c2882c937f138c26f856d218926e60828e4e936724e474449a9927239e24cfc1051ca525662908aee928b041c733493987c61ce2488c21507c620ba487c1bd0376047a46cc3e5042620ba22dc45b0c35235e72681031cc1234e57f843c91a33994467c1031ca123162c78cf890ab44dc0a4855f07a5214e08d9139024520b60818e5c90570414724482782062fd23fcc3bd114e0e7a3efc1071cc11f2e0828e588f7309c48b541b7836e214a3c9c6c10f7106d60da8b248f230d3c625478d8abe26fa2e7c1b10ff10626032818881c31e3c07045a38b9e168a09dc01b02751dfe31e8ae28ed30fc45724767802e267a38fc6c321851b7636086dc8e2b1b04557471388aa300a381c01f142d0fbe00783ee847f1a0c65e40498c76007c024423d847e0dfc11e469980d62842302c0170c091a360338bba817f177405f468b8d0a295a337c633168519b61af87868bf30e4c41641558c7205520a1c355028517d61ac8cc08a13158c28445f380d62a622f8c64b168116ce3218c3e8aaf18e43e5455586c2306a0eac64b03a915465608bb2894b1574528447d8c6e281a224c63f22fd0dae381865e865f0fac1ce4309871e468217bcc4f05610bce23d827710190bbe199837104d10bae29483ba8523217c3fd428d8b721dda0b4c29b04f9055600c826503b9054e312861f089a0eac257843882871d5404dc5e10f09025630383730c821e1a022c045012a057404a804502a6011404d809481cb25144688768813706e40dd8159135102560dd809513b601140dc89b2812b011449c809b01ca0c3c04a40e5837e06e40228939029e243c0dd87910f1a19bc525868d0d1e28dc0518075170d026e0df81b9008a24e40a7890f053219bc0dd829102aa1a2c343828d142a236467d862a812b06e40228939029e0c844ac81af0376026c2f985f50a9615442ab8555148a290c38f8a2f0e260bcc04a894511ad026e0dc80451272053c4ac81bb01360bac17b82ef14461c7c50d8715012a03943c985b30eba0cbc46788c511a6050c2ea8a450e3219b43b3866e828706fc0dc80451272053c48781af10e612ac3bf866f0df219b2072c37b0c1e1b943998776813706fc0dc80451272053c487832112b218540d781bb0c32209c8b4836b10aa05a41848a2f094a0394224882b0b6616c42d687df0286290c3468031074219bc20d864f013511260228939029e06e451785f1015206e40228939029e23640df890f0c0e06ec30c837308fa28f42498495083a1a0c1df83c1148a175404a87850ec2244451b8075089103960d78939064245a4252894511a2209c88681bf037201140a7890f037626e407285f100e601d40aa87df0d321da43c944a5837e06e40228939029e243c19081bb094a12ac3ef866f0d1a17e43c949b9904e20ac886817b01c924e602281b9029a289a04dc2990956026a429c4a500ea21ac42984488cdf06e40dd89f5029e291a336c0450c2a0e043a18959037e06f4337866d00be26e45e28033007224e24dcc1b9037626e40a78a028e3f011438f8b328f2701140dc81bb0f251c7e0dc81bb13ed01160dc81bb02e601145e68d030d022e643b08b170e6633d4636871f1956335c66c4b17837e06ec0058005162d336634086150c1e0ad438e8017154618ac31b851099af13842898537162631a25cccd030d02181c1b98b98962f027434c809e936f019c21d47b98e5e1ee2022c0451a061a043b18cd7136d271e12b88c6936f181c1b9878692231a04349862a808b24440dc81bb02e6318438f8d03195631f434081bf070a0dcc0de89b718f2271c6328637197a1154001800700d610d41d58bf504fa11b41ee826f162e011402b90f718d12c5e63c8c61070206fc1c28b9d0482085c6708912938f2c5c4e38c77887e20da4e3c43b0e72001c00181bf037a0f741f58059173926de48881b9037605cc630871f1a0632ac63e81bf070a0dcc4db8c65138e09fc138861d04da2c5c1cf807700f223ea58bc38106f60e141b984e309ca33b24e3c1b9037605cc630871f163126de31686810c0e186465e8455000601ac21a83ab07ea1252488c1b9037605cc6368911136e10843ce871f20ed26de0dc81bb02e631b40df838506e611b413f847719b124460dc81bb02e631b463080711a061a041bd8385087e) (q (ReplayFast.packedGroup 6 0x26cc27184dd1832019460185af1366138c26e84df183218b42ee808119ea1502040c007002e157c2ad811d0102016267ac61f0a5e0b9460d82b502861c9260dc3050e89105e3508417014130662d789b309c613743118017001a009460a811d030a235c2d789b309c6005c26e8623001a009460a811d030a300e2898c02982b0c0c5924c03872a187442183bb07ca34ec5a1c1031a712c962af91369513125421c49b3856e18b44d98e731d363a6451bc65710f1286e1f586de936718b468e85ae935339e469e88b7a3560cba36fc21d105d184e0dd81bf013916be15b85af09c6294445b862d14363aac72883e3002e188c0818e6505760614012811d1a8e04e410e81cb007a1ed43f945af987e18b45a18c1a832f0b94102410d810e0adc08681970c2616bc31684e309be15b426e851315de1874751884307760e5c86245af89c6137428982b70dbe16bc27184dd0a2629c423690888ff339b439bc1031cb11b7e739862d15de39e20cbc087056e065c309ce730b5f3a0c31688b11d31065e0868087056e065c601862d1366244446c8d49042320dc43c843f21920734128821100ca399c0818e528423003c0528e53020606147334197810e0adc03389a90c5a29c423681970b5e244460c8c150422394a2d7c8011d11084641b88790c3a4324850886f0ff2072c1ce86df0dc214a428b852504220f7c39b85af0c2526a63168a71164a39e2086c087056e0434528862d11a323442728e8711623aaa468ce8b1d6622c610a86a6832f3a2c759821507c624b40e5410d810e18b40868e731d0628dc74b410d8c5a0adc0868b431d0e2444755410d8c5a26a2044c43f16bd021e3118197021a138c4878d17005a005c2e988d119ea13745448d1f024600342998089010e186c15982b105ba22c2835c7650db9419e07b80a0831b06340524d1789c613bc4688d1709b93a763c38758916f3a6c2728e968fbf18442a0445b88a2116a333c4850a660682086c1970fbe199c00b8cd919ea00b468f88b70a66186c311800d00ce14dc28982bb0c3e0acc15882dd1a420b64316846304ce350c45888710c3a14e4136839d07ba0f5c25980a3021a3a7468d81031cd2399c3f68e6a9d3b0fec02c48b18246137c458859d0e9e1af43504d439cf639e44fd8e7c9a430d3c6904d1f8c3e347a690c351165928be3a78a2e9a3f14b45ff84dc945f0cdc3bb46678fbe065c33384dd09ea0ac416e8a2f11ae18b468e4a2f802e06143cb8a2e9a3b1874136839d07c60f947298d4902061e5c7334d1b9caa394c72b8d391a3308745f746679a321364333862d0a2620b415882d910e2187429c826d073a34741f18d1b1ca5347674d8e9d0fda3a6268dc3e30206399a333c01700ca06140ba817102360d4c3334a5d887a32b452e4d1989de345e26f855f0bba20b42a04d1386a2082a687c0250411069e2f181a68f2f00943cb4d0d8eee1a82684c3e308e61f12681c3e30a5222f267ac01709f606340914cd9837a06ec08d48b7805a187c26e85f11972138427d8bff0bbe22dc30d81bd02352f1629683fd03a92abe41c839e84cf099c12f838a8fbf065c3ef861f105a2abc1ee8738955f00b40ea83d70bca14f42ac8aae8fbf1f7c5e28e96983724e475547df832e188c5a1862d0c3a3a64136832f1a86009415d87de968718b40828c1a964b11b44004657a192428443781cb073a195c36f49f7894a19f24fac23100b920b617282b089af041c72d4197832e138c26b88d119b220b472a81031cd22e2c75d482d905a27dc27187d32202137429b8b430ba633d459289f499eb3914676c27115f92c9627184df0ada1eb44408103218a0e5c592862d1ca527d64fa8e4e99c339740818e4893ef138c2e988d70c3a210c26e8513160e27da66cc8d109ae138c7378e7b1cea449c28988710c3a14e485884df0ada18b42128e7908e639cc29b8e7d1c8e0b6c3f64a519cf6139473b44d7921e138c26b88d114a22a2603386230c42005c26e8123001a14cc296818d079a2a2430d4a5194a2138c30e87d31086440426e85130c5a29c423683bd1d322ece13881f294a3019c48784e30c423a2c2728e87002e1374277812309be144c2af818d0b06186c228843908da11fc8448e8289af138c528419789ae2ecc66c819693af084c89f41979d1618b4744861d04da065c29b89d71d192ece5d98cd9a0ee41f4159830d20bd2ece5d98e82980739d430e826d180639cc3168e79065e34f4007802721d2335e72d8cc18206391a65ec34f0639312e27a84dc96fb2df43944b0587ca0e7226bc82b09ae2c1462587d3220218b4755821521760ac2625cc4b020a18b430e826d0c46394c1978d39004e0aec0838e4498970414726862d18371874136839d07c6394a582c6230c3e39dc73a8c1b1ce6041458287990ae60aec72d4c1b9cea300e30e884308e60ee431683e31cf1135e6018c1b1ca22eec4158e550c3e135c30e87d309a2440415886ab05b2009c0f682131a71306e4158bbb1806019c08287d32202188c00b800d0562009c16c8d47042607b2601cc03183530fe5a58e969837394403383950c4220dc21f89b70872177c24a860b0c2214442e98a149807300c0828e96980704145e2c61d04da0e741f1862d1d552eee5a98e7697671874136862d073a0f8c744482b90563a1a5ccc5b50b7a) (ReplayFast.packedGroup 6 0x288a8cdc00f01d6008c02d5195872200ac0715193832605ba8c8c18502dd45fe05b856d061a064c0bb424984921c02856c38f215945f6340917b8c6a0c228bbc76d0eb145d642e832e96ab0fac10e8b54a2e70854369516f880219ea5a6c62d0c8a16cc5118401046217945a6867a9a1f19141188d0e818700b4061516ba26e18240c84235846a442e00981de974f00140048ba699db01ac243802b19d9030e2d9840104620044061428b87220a2a4a1c487128543de87b910aa29b1db48a6510ba10a41841dc910b03d53c863428f20940f1a145034fdf9fbe1914815516987c60854092515f8ab21ca28a8c56d19f12e9e3228ba6a2731cec37751338eda1a6a061c2070186016a894c4b3055203fa88ac7650e5e1b6a887c76d19561d6c53f83710ebd442e106916e86c30d843c3510380ba0164154823aa1ef1acc35750f584a21a7a85dc76d217632aa3cac795106143c63b686f68fab111412b87d4a1d3225435850dfa31a1bd286dcf850d8a3de2869cf1f0d8a3caa868c5e70f0933b61eb88d307b52cde59b872294f71eb48308cec8e5b1cb453d50c38d0a10f2560c2750759031656080c4a18310fc21b50bf8e761bd2469c5f3090e234c5f550a78e761c8a19cc7c10169031619c8323044e031410481df05360d5c627838a974f429c11481df174e077285ecc4f008142ee3ac90b386aa1e1a851c6f7144b1bbc1828a24a1230f741ea5089856e1bda51bc62d146d421e60d872888c70f7449d430f88c60c3a81dc6351c6528a64af8a289d6718d43168eb2a05318d431690288917122c241861aa0271fcc4afc26d2162257c1cd4ff388ee317a790c59508753a9631a8fe6836f16c40db4e9b81d6027a4cac21504e22652298c53107fe0f6273cc43d1cf210e20c7c18f023d2cde394835b166d39e62138a8715fe17c271cc2ff0e89350e1a981a8834f18840d3481788ea205c4434d3d8c6a3f524d9c6371365069e0d391330aaa1d8a68ec6390c6a18b47e14d1b8c6a18b47904d178c6a18b47f94cf587c6043263bc6350c5a411260cc62d1d9530463168f6a981b18b431a903a97571ef43f94b338c6a18b471c45ed8bda06a255ac62d0c6a3dea54ac2151995294610a8995932a07ca2fdc0570bf60172458c639116128de31c8edc944f18dc6e74a178c6a3b321dac47b04ea0ed2503c595087927ee1f1884510720ee445387d690ef09d423d88b88dc321dc37049b38c6a18b480949a9856e072a4a2c20d00ad2346103820b05f6090a45bc21d140d22c631b862d1f391e661f283b88f2701645d580568ecf14142048ca68dbb0f8c1db46ab8bfe182c246465987ca1f12148c6af052207ca234c2e50e510e0e29083bc84e7036c050421b86ba06a2086c5210775039673d86c31ced021e1c591730c2a14ea040c08701020434072862d002e0e0c30f802d189e0adc162821b04e50e0e0168d1f056e0e5430f81d50be213742708cb917020f7427184fb0222177c30d81bf17f2015c106882e84e7005c0168395165a082415a820d053a090c690838b04e62fe455183dd09c620ba10dc0e50a6e144c316861f005a313c3118017058a0aec1c182b70c420b6417082af1a8611a4133838b0cb2138c26f856d0d561d9c2cf8c6b0eca21e4438861d0f5a21bc29c90b10436108c1cb8793020639a473386dd1cd51e4e7298e550f26395a355c01701ea08ac02b805b02162bfc05146598a6614dc0168623057618b468f82b70cb21d9c30d84630d7a1a843b288791a3621bc37081031cd1196600b80f50456015c0858c77014511a602280bf15450c3e234861a84373a9475187ed1d4d04ee2ef918081cb18b435589b3005a04ec03286590c3e0adc3cc8ead181a304473284e9118e21e43e9825504a6432443787a30396083410d8207041209ac172824f1d5e0c3c07286dc8f33139451346ab8276019432c862d056e28547568a371d55196630f802d1cee294432c8e750f32294431687a91351196673d861f005a33e42b686ab0c390d1e1ee846d150d08461ee851303a904ee016862314d504360408087056e18b4086813b0422138c26e84df0a2614dc2b683470cb222c426e85370c5a3ad45998e528cb318b47458e891d0a3a343978879118e4314436886f04a210fc1cb86dd0cb21d9450b43479cde39ec73c8e7d1c8e0b6c4fd4211810e18b415b8347116e2344458821091a318b468b413b8c5a019c22e8a7111a21ea423f81bb182e04ec4da48b78c5a0adc60c4347810e0434040862d056e187c73d8bf91cf222dc69e80271a3e306c43c886f0e2a39f429b872309ba13841ed8cb90b6a0d1a468c62114e233e42bc8ab5090a13d454a410d810e18b415b810d11a22942086c087010218b415b810d183233d403288792192072c10a89451d5533d631682b719e904360438081021a18b430f8e771cf239d445b8d3d004e1ea43ccc0651cb615cc3cc49b39d561394759410d8c5a0adc03389b314a2043467ac8792192072c3d48cf4936718b415b8bbb183226cc68bc6a719eb08541098d4898333a2c51b8e889807061408e4ab589ba14b429984df0c42019c2bc87a9182a2a540dd8ab4952b019c22d861b08fe10e24d9c0670f53188c3d448d781ee124a2d7c2a7055a0282086ce8b09ca3a1a052c09d152a0292040c087021a306403288d70b5e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c59f45238fe61fc4858907d24561092087c08b070a0dec13481bf037623c4128838506f609a40e286350c5a000c003806500c648d404c86950c42187c30a81bf0376183c0de810f182e0474271851124661a5c3f987f100b209b483e839d157a24243368cbe821f000c0dd81bd021e09441c2837b04d207143168003000e01940319235037e06f434b80590a462e5c10e83eb0a91148e001800704a207141c2837b0c5a09a40328063246a1a5c30f86070c32148c34446b584de294234bc615037e18640de83dd083625142a4466d8c0e0e040df81bb070a06f402c83d9048623440f385370cda1d6c15788528d1318540df8619037a104402c89090a920e7410e8831175a2ec484281f788ea0ee20e2c08b070a0dec13481c500ca31940818c34838b06fc0dd88f08133181c307859d1331022e1c2837b04d2094421f8ce70d121a5c04c808b08ce324466681f71752455c6578213038a42b492141c5999a48bc1868045056615b415b84230d6a0712917ccc9199a11cc2b4515799ce0e141bd826908ce094421f86890d2e022c66681b903760c2461a922f1992040c6008c6508ea455c0b741f78c2a06fc30c81bd03ee0094184805900ae08c420841f7999a07dc0119243900a30020fbc381037e0e140de805900ae0f7411d840119920dd40fb8c0108da2cd2920c645083148fe91a8011247948d691a8c5ca47b06ec0de8cd9023a0adc27187f4a47711ec1de5239856e2d7a91bc105176948d60818c28a467073415b8cd8a463041c6215227859a0ac2646c21d042e3232912c10517c1488e30386190c86125289dc105181d0b5e00e82d6967f18541c08619167d1a460df81b90d212ff66598ba500c22ff259fc6430c82104c59f4ce782d2319a071c39101c50b5e16b8cd898cf0e141bd8a2b956e09a24ccc0450c2a181c0dc837b0c320dcc9114169956e05a2484cc6717720f94673406188f60f9403046919456018449280b1121101860df81b900c105a60458099133210fc22e86970d2205a24ccc39504a210fc30c860f083a11ac13286890d2e026404589992276489c912922f8c0e06fc0dc8619005212340685227a276489c3138009083a181c30c838506e6123451d8283040e08340e487f30fe242c483e8423245709342b6830d0089489e89d841d0c0e1864315848d147605f49159227020a48b64028bf0a4571384914c4dd0ada138c8525227900a303a911c189063926663078619072a1074235808b0132099421f841d0c0e06fc0dc8619070a0dcc13f8999019e0354015848c933309449128999244548964028bf8a447201490acb9717fa32de138851c933309443c98027004626644028c04933320145fe898f84e211cc3f1416984a2181c0dc861906e606f464b898f187a1e4c0128027004632dc66f81691812123c137847b1306049c5094793837e06f43c9498f992e263c4cc913b871e44ea4cccbb1072a185430c841319be0f944cc820d043a2f7467b498f9762325c1c08385047232dc4c783dd07d60f9467b921519bd4886282850b0c3508d6319823481c7008c071521f86aa0c7215ec2bd056148762f2853ca43707e415852198a1e18ec37a521787c622f21acc44521490d4e1a98358a42b190c33c52138ada154a2a1c2e50a8620b20cbc649032d484627084df0ab217942a0520f8c920b94904520d8bba137a905c20b004a090a904c209053a082a903c68118d5481611582790f492e0e19b831c8ebf1e1c3af8b82a4070c0c15852018abe159426e51ffa0b2474c2aec55d183547f61548100a3f73a142398e82a3f315642df861aa3ef0194033859ca3eb0cf43bb498d872226328f9c61f0c4a1a6a8f8c2a304d147be25c846aa3db0a9413451bf869e0b9a592c63f03b90ca60118328903312fc8df477f85961dfa2a7c64b018913b615784e109be045c0b9817500d22b821f3c4d902ce047c192c2fd16490bb617e9136857308541f18a6107721f1441d8845210a16a4864886d2202072c32f81ed064a0bb42a786d7057220641f384ed23d713343d6418d80ce184c30d845b0319301e3138009180d32ae3b6868119561d6c2f085b50b3147a616f91e7857e0ac28f2c7b504da00f41ce813923bf138c09050bf8c5e140426f84dd217e17745488540a3bb046c09085c10321476e321862aa3b316d42f0861aa227084c88951d781f208dc206805ea3ab0b840d451b1973246c20edc2cb0c7a076a8e9c2e50c921caa457c2b5115e0aca8e8d1a3103539ee73d8edf032a3ce28e7c46d1239473629f853d0ab60f5a8e4c16f06b30d6415a45ed819e17b406951c58052080a8e1c4bf0d7d47062e38190a37f0ab407e51bd80020b2c158877f8efe0aca39fc35705420e2a2b3c5670e7d46ee04f84b3018226d28dcc69f0d3646d619f91b38b7e1dda523c625148d46c62ac8a5ca35b16d42ac85dd0c352bfe57f916295232a4437a51ab888a108a8d3c2f905fe1bc257fc3af15fe137a5a3d163075615645a350a987f242a433a51a1819605da8cec185014910be1f2842e810301c40404c958d8232522e7c78b0b9d030e32580c2818b009406248d380d6234a525c685149527d601289f4974f18cc5d342958c5e0a5289cc62f227114c632385308e271a0c38943ef80460fba45dc01511753c860368f20940f01b45034a238c86) (q (ReplayFast.packedGroup 6 0x18640de80df09fe30d409e843f0d062adc61481cd0fe609b41ce83dd00b2001c54440df81be2eb4043839101ba2e6c00880a900e206ec1bd838506e601b448d8c2f156e30a4134827d04ae09bc4dd40df810e037405486070c3201cc03a849501bd06be27f9230827b2e6c008813c81bf2e6c00880df184e041c62184ff186a04f691e8b3e81bf1b1c30a860f13be01b448e8510810f243c06e8b9b01be02a415b8607070206fc1bd8619070a0dcc0de8c3d172622ec27f8c39091e021c23a8bad029604f40398075084221248648ab7039a30a209ecc43187a2e2430381b9035e06ec30781bd135e25544f5851b0a9604f43e783c7098a17f40cf856f069a0d0c4f689ef13b21d542cb4bad9886041c6134b93987a243c27180dd173600440548071056e181c0df81b90376186430781bd186a11ac2228b3f247a2d7c039820d135a015c0568027091e278a59fcab71851277e0dc81bb1759243e487801d19b1243e5cb890f182e2e4c5e58683087e2f645f886c70c2a0e040df81bb06f6183c1c28373037a30a408f8511183a336400180110d162e6c3bb80dd0d4618b48a28243199e2cfc4ef4c1d97262f6a60bc43f186a06fc0dd8c3d088a2f2c05185570129243e5ec8bf1121e2e5c61a8b93179633641cf8011003a20cc5cd8c290f76095c53e4bd9921e2e5c5ec8c35037e06e466c8003000200440688b9b08da305c2228c3d0be6196461c4c17873e20c441990850f3a1e6461c85f3084230f2602c1c117b70dec1c2826897b32e4c5e547d9979630d400787d917352ef60dc81bb17792f06045913c977b01a40b74bad8b2201b40b84ba98936022a5cbc01f19b12e4e00b8cd896c704140818c72922b06fc0de805f07020dec1c28373173630bc8a28bcb17e22cfc10b80dd12292cfe1c0837b070a0dcc5cd914507d630d2586c381037e0e140de82410476009c00980588cd706fc3354ad7820631924bac1b9037a25d2507cc270a5232024bfc1b9037a283c4bf812f10192afe91b8b9a95570abc66c4a9f956e3272549c21303952a3e87e81ee8d2f06e40dd869694ab095c2b447af8f5e323465f4a3384ae45ca489ca55122600d44b949d1908214e43f647af8426085c65146178c2e445a216c257113106561c8842d228102ae0df81b9037606543d780ab151e01cc4e640ab815602bc519492b837e06ec4e8892b00e62a4a536c56d08461094236819494b3212c4289061145b1e8c510d0d7158a445a50ec6370d451f6630a861907621f620b4c1bf0376184c0b4809e8fb3104c3ec49df843a245249ac1bf037623f44ef893500e62a7a4c8c08b0145261e0dd81bd09fe2aaa4c1c4550b95259e3228ae8925315b40b8491f8d02204248bc3f5129124263ab8b3a920301b40b74195837e06e40ca8901121201e448380b1122d24260df81b9037623ec05888f6920306e40dd8077015a01d44d3419591de01d40ca48ef837e06ec48f807912011f461c0837b070a0dcc5c98bdb07ca2f623c3c59702e104de0dc81bd0262261c4b18137132104c60988b0d025e2872098c131025a28b234bc06902e11a5629085291a151a469168c3c8d1f1a3c4848cc8840b08a432282048d1f242466a83e917511a2618d85930089194e55e8617a0c6435a2cccc6d020630f20e2c039006e23ba0cac1b90376273c05589ae82fb181c1bd860f06e60c742ce804481172adc045410f8d0229d204cc6070c1e166418d8596811709443038381037e06ec1bd8619070a0dcc134808b012a0e3431b801b08fa027c032806301321a043158cff021e05f411c819507ea191c1e086bf0f0e185c13a861507021d0c34481c515ae296456c865317711a261c0837305ce06fc0dc84770fa233f46158abe832b18dc340838d0c5605f430a861908320bc433091f30eda185c3038619091e19b40ca8688838b06fc0de8983125200cc52c41958c2a181c1c083730a820b9c0ca8c4d18a625146174195832a0712344cc8118fa251463041c58372259c510417d8c2a18641849240821f06fc0dd801b013e018c1c6806501321a0431b862b19fe001c23e83dd0c2a181c1c081b90c320e140de83f70816015c247823b0c921d0c35f91f30eda043c67b8c79182e312413a8bad1261043e0be86490c0e18642478cff021e0714336c47b175a337a0e2c649038a0ee46758cef04ea1cbc56c41c5907e41f4401410f8c0e18642478c09180a30845f88c1d175a1cbc2948b62812b0714045838506f609a41288615070206fc0dd8619037a043c347809f000e002c032806301321a0431580950cda016402b84110c9608ea336ccff0c2a181c1c08619070a090c20d866d1212123c3488bf9172e302460b8c05043a11cc536466d99fe181c30c83850c96191c35f849323e61db430b86910cda0fac59f8ba48cdb32fc68a89451a21185e90a8bf8812b0e141bd8269011606fc0dd868f013e018c005806501321a04087862b038a09441c086970d12191404a856d047219b43ad830d0c861a5430b8bad88e611dc6024b3f97822ef44a2c6c1163119b63b6866c8d2f06fc0dd809f00ca0264340800b000e19ae0de80590cd6015a34accdf1812181c30c848f0c2a0e141b9841317620f9414186908d1f0e141bd801704d11a261c2837b04d2181c1c089990d0224bc1788645012a42ec11c87590cdb) (ReplayFast.packedGroup 6 0x1f661c28373050601c463380aa8f27317412b8b9f0f251f3e67189df18d11f1e03d8105020632ec4ef8c608f771a4403d8103020a2fd44ef8c0e8f3f1a4413a8c228f3701e44734691886202c430a81bf0372186403585f30d2209ac06a80cf08da00a4011841304e232cc5d283e5126a0ee4128879e8d231e6c2f9807b020a040c4d586908f37093c40490c9101e09b403d81bb037a04140818ab70f26277c54f8257039a0adc66c811f0022138c5828bb48f270dec1b9831d18ba0acc12b889e8d230dec1b980450d2e0c722b7c7a30fb910c6218854b835e131603d810502062f844ef8bcc886306fc0dd808b01462fb2058c6070c1e0c3402284c523ee02c42188ab717a110c618681e70862277c5de80b10a96022c2b784450d221bce55b8bf88d2306e40dd813d8bfa04f42fe807b037606f409387c70d1f01cc4a945fd80f606fc0dc81bd1216049c479456f956e325a2a5cab7192102c6186804503ce1314303860f23ee10c44ef8bbd01160acc1c283730a962f5c6008ccd04ae02c415b8569a35221222a5c6070c1e47dc15b8bed13be15b412b81cd0fe642c48d58c090c0e183c8fb861910fe148a218c30d008a1314303860f23ee16740358431061a0acc03d8103056e2f345fa8cdd0a470dec1c281c104ae09a40e680ab0fe209ac56544c5861a06e40dd816f064e321a216c257078343bc55e4327820601ea16bc6190c2a104c03d864f042a1a3c4ba8a6e83cf011430381b90376183c2cd89010b2d05460dc81bb02e1053603d81b9037a037c50f81271311037e03d81b9037a04cc0948964812b004448d407b80f60252058c28314d9025606f8c3d016210fc0df81bb186a11145e580a304ca025206fc0df00f701ec626850f00f6313431d80b1087e269206fc0df00d62fc40a68bcb016210fc1bd838519fe054451580aa82a3037c035814d0d060e44303861902a2125206fc07b189a18d4341839101be2fc4315814d016210fc03d8c4d0c6a1a0c0df81b906f60e1416b82cd04d2336434f800119f6033a06fc14d179602c421f8c3501be181c30c80a9092a02a4058843f029a2f2c61a868301be0e440a8c07b189a18d4184862b24460f040a841af837e06ec03388f0816302c45e5807b189a06fc0dc82d71852095c16682b319b206bc1868003000200444198b9b0f7641f453e824719b62fc20d7c1bb037a336408f801f09c60e7c61a4151961a2452058c0b1187a05360df81bb0936019c61a801702d102c603d8c4d083a022c0a680b1035e247c058814d083a022c0df81bb02a2079c309913d00c6309c5f88477084221443d18bf10c0e06e40dd8619092609d450989cf029e093a0f3c07100f631341c2801b0fb230e43b6864314fd054604586070c320e141b98cff02a21e6c24641af801600143094151837e06e403180d10002184a058c14d083a022c03d8c4d037e06e40dd80b1035e079c50489c1064e0354135824b101e42c4211856d02a2011418d8c26864f02c420e808b00f631340a681af03ce06ec4e081b9141211b42b4830d029e2ef461341e78116181c0df81b90c32183c1c2846b0c6a1a043b6869d012633ec06a90cb194106be91680b19796053420e808b00f6313430c860f04ae30a431e86810eda1a8c058846a829b1074045807b189a06e40dd817d029a26645e58171000606bc20e817d029a1a5c348414d883a05f40458607037e06e40dd860f037a15b4211884910a2431c3d181e702de2ef4001800723ee2fc45e5814d04ae092c53e807d17361f1c05787931412282c61a88bb0de5053603d814d1899079e03d8c4d02fa022c0df81b9061a05b4126824f04d609d45f880cf0002184c5e581af84ae05365858c288163008488d407b921e01ec5e58017056e06fc0dd81bd0162001c0328067184e30f404580a3087e047427181071886261c61a8ab718522d7c852820d0ada015c02284e1064e0abc0f340b1837e06ec0b48613175230d2043c30d113101ee59f807b17e2243c15b8087184e041c6218987016201ac03d8bf1121e0adc03886c7010e309c0838c43130e02c42f98c05035e05342368c39186a0e4c21f8683084e29849088c490c5a0bc20d7c1bf03722cd406a80d1173609ac0149113185d05360838c4306f6186430783850d161ddc34186a30d4218b435f413d935a01cc50440b1986a309c0e08071037206ec1bd86190c1e0e1461e846b088a02c409e89ad00e609a4504413d987a309c0ab81590fa902c60df81b9037604f2043c069085901ee038890f056e06fc0dc837b070a021c03d8ab7185209a412b81cd120e1fc40588aca827b23fc0a6890a81bf11148d28c3c80f72adc48782b7185201ec216806d04ae30f429181cc80f730a4363890f06f604f40438071056e18540df81b90c1e0e1461380df039a1fcc3de807b00fa06bc61a8511088a30f4134890718b205442c78920827b021c48782b7027a30a45518003098a10b42a58c26885b06e40dd816f061a10b22a5cc2904ae152a0f3c1e7185d152e0df81b90376241c0a688f8898b01c45ed43c7829a01ea09ec1bb037a007408e4087837606f406e8b9b00220474043890f09c603745cd8011056e06fc0de88bb004e30d402b8059041a0f744178b3e810f021c55b80df84ae30a2043c087121e138c06e8b9b002202a415b8607037e))) (q (ReplayFast.packedGroup 6 0x1afc06785f3015201ec09a812c830310945ef412d837206f44b681bf037206f447481bb129602ac0a58039070a0dcc045827f12ba0754039832b030216b42d8896907422592022c07b0156052c022812d020a1f3a096c0ab008a01b44ef8039037606fc24d81bd117617cc09b84c5157e183c06e80ab007201ec0df81b903760dec1c281bd232e079c0948a9f003e046c55b8257055e09a448c812d120d131601c81bb037e126c262460f8156277c2f9813701ba06ec0de81bf11ce00e424d8c6711da01e422a88f2808b011405581b90376183c03491968c1f011430786130252338a309c039037e06f445d808b015600e403d81bf037206ec0de801f227a04a46078be1176a037454f825711da049c483460f8d1202aa2fdc5372239011601c89870089166601c86070c1e006c8fb8612831301cc5e44045837a00e40df86070c2a011429d88bb0c1e165c05581b90c321a5c0c4808b026e04a45f08bb5153e037412b8920826f44ec03d40458c0e183c2cb81bd134201ec0dc8a45025a2c7c02282af026d104e31b8455123a000c1d54383802a038a16bc7af17722e8410a8ba48433190c5744195800e01620c6cb3d070505a622a86830d3504de5cb803881571a3c030c98700730b5c09b86430702192c1c2864700c20dcc17382b1037206ec0b4806d232e00e40558ce70c32187c35f8195082504de01c81690156339c30a86070c3206340dc81bb02d2018403689df232e079c186814b007202ac673807b0c2a06fc30c81bd026e104408284c50f9e341454f859907c6095c02f813d043225ec0198bb48b3301840b4806d07220e041c28ab70486025411d4137807206e40dd816900c201b48cb82d70c3e06540558ce7070206fc1b981bd0c82191417382b1026e166402f86610825166603082d707020dcc322864105ce0ac40dc81bb02d201b48cb861f032a00e40558ce70cc6104e16685c2826f0b5c322838106e619041738061070a00e40b481b9037601b40b8842714760a0c05589df0c0e185429d814b19ce01ec30c8413026e2ff43e882711256041434a87ce85af05a40ca83912282183c30c803902d206e40dd806100da05c421389df232e079c0ca839100f618543038381070a06f455b862b0c6a144408e811f00020044157841b048608241eb81050f8e14ec68282d7193910c60368150832b1a0c0b4406180f6040c0b4803908ba01842f980ab087e2fd45e68ab7246a065463c8431073620c43d98b55173a095c91f4431837e06f41ee83eb17aa2e720cac1690d0601841c886432281018603d8103015600e421f807b0c2a06e430c81bd18d2018463c84110fae0f8c4189085077604d4095896280c310c46348169072202ac30a8619070a0dcc34181950006001c0358bf50cd60a0c5ce841300c106560b4803908ba1a0c2188385037a10f40ca8b350d1e163c2cc8025046200442fd459982d21a0c1c8837b06e64504320831d115d06560558c6902d200e44a88599141e19040ca4599815600e421f87c30775086610c807a886300e40b48427085201ec1c8862d05e248445b1418d802e06320b4c4310c1e186401c846b0156005c0b48063037a06ec08e84e3037e339c89e843f00f60e7c41981030f3a2fd42a5c477084110c60dd860f0c3200e42358017015606fc673913d0b3102ae055843117ae005c045843117ae01ec0df81bb227a2b5a218c60f0c3200e403880ab08d50c9e28082cd0ded00e603d832715ae00e4193807b0d1210c2193c07b0a9601c401c83271e420dec1c281bd0de61a2c2c78003008a02c455b8cd9246a09a4157825702fa049c4bc46f380720c9c790868f96c601ea2a5c54b064f06fc0dd83270d1e1bcc4c88bcc8de71a3c01c808b0d1206fc0dd80a30d23489403d468f80f6022c0be868f024e1a42347c08b064e00e42228c6d0a461a2430a81b90376183c0de8511023a000c8cb417d8d1e05f2348c1bb037a254c0df81bd12fa01cc479468f837e06e40dd868f135a01cc485468f837e06e40dd807900ee23da2fec56d2355148e31a914c8253041403d40df8022038a058c07b037e06e40dd81bd026604a405880de835f2594058c8e900ea252a01cc1bf037600e40588bd7014606bc04540b1807202c4045807b037e06f455b8c9104ae05f4093879311d910c60828cd082fb06fc0dc81bb1412269c03a8906815b01ec0df81bb037a02b42fe81270f3623b2058c039015701ec082810319a2277c6324039816210c434880391a0205f404584450a461a3c210814d10a202ac3d191188d1f06fc0dc846d0d1e1a5c06a856d04d644148d5468f84ae1bca291c07b037206f44be8127141105360df81bb127a2a9c03989e2815705f40df81b919d22ef403480cf00022aac0a640398d22022c21880b10c0e1864054803904d6124c055413d84ae2e7c6654039811601c40df81bb037a093c347880f101211b413690c9027a2adc64b82570a46332c15b8cd9023e00442718bb1073a037401c88ec827b06e40dd844502791a3e03d81bb037a093c1d6880b024e43ec05a879300ee1a3a3c9c1bb037a253c03a897c8d2310c403880b100f60e141b981bd07221a443cf824f101643ec3ec846d0f760eb408180b518ce049c06e8105156e1e4c4ef806d153e2ed412b809504fa25da3ecc7d90d0601ec21c806d104d) (q (ReplayFast.packedGroup 6 0x1732332caf516360fd42f4c5e512790c2e26f84dd0af214bc0a642ff8bd2324a0b1c2ff0e2e1992023c63b0dea1bdc1c6801f00920484159812306160cdc8e0804702c5199633289bc84b31b04397825892a711dc222842092a30abc635494d9ab6252e1f487a6929311cc530492d87d224b452f493d803e0eac8b184ad098924d67ae80671bc924ae25f84b90d41248649083e3217124865598f609233163c8924915a35e072a487c02d1d89243601f809c920b11145c7490182e22b340ba48ff91e2187236fc3eb0dbe3e9247bc475112d23d61f5821d0396329432f48f1908609b41dd88ef8a26449c1ce48eda31601623d3c4730f4d229e421826d07721836453839a8733249c1cc87ff0dae1832450c001114123ae13a907e8917164424584e091d315f45c248e7a10a2c1a46fc4ff142104a609484e0917f3c5429b8f0290fb0f8c43e87d69177462408e448b8c421644036848a914306148dd489f89ba15e40d7489989c2122e24584de8b8f0cdc2e381910022058a190c2ab05f604da0bfc321029e04bc0bf468fa21a03a207fc6850d1d010e25e804301fd21fe18c876306b60ad243ac36d06f20a0a14fc29f01f921362ef8492905f1a6c65a869e904f10d421b862100060eba410c3af109a0e9a3ecc34f037919c6158834f056500e601c908e8ad7140426e454d855615aa1cbc54d072e4562203c407129115ae3388b5082930c2c2b59136808f011c0a447d18b7a12d40a647cf8ad60c2c3a047c78a6a13823e1c2751d0d0cc61988351026d1eee60a811c8f5f00040e5839d056e477a3cfc91d0c6e08fc0c089828f3713c40a64793878612bc20c479188e609c4883478b8d8a2cf4857477f95f607ba3b4c4b323f91cfe257814c8de71b0483f46cf89b21bda34bc3f902991a562b08b7e8d2344240e6468f8afe10ea2d7c5af0d351a2e00f84ff0b311a262c9919f09da23520d0c5df034119b632585f11972177c0a6466b8bbe16d42788385029a0604584466387ca11d458b466184ae07322f1c5e30bd21382117c22b045e04da30dc4ad08060eaa09dc4dd0276138230cc4fd0b3118566f880631cd9184e1c9892e8c1f1004013805a8c0f1a1467645998b3213722f9d0ff03d5175615a82b11a420cc409b45b1842e2fba196c32d09b900e601c877e8b5b00e48de45a78072301a2ccc03915fd145601c90bc8a0700e45a344c58072488224dc03923f1123e01c873e891700e48d844798072297222dc039148d10c601c91d8874b00e48d643a180722e9a187c039061d0e2e01c8e78870b00e424543818072292a1bdc03908b5099e01c826686e700e4281425b8072096a195c0390f21097601c825c85af00e423c427d8072302a0dfc03914ed06f601c8ac8837700e43b44041807201020dcc039120906de01c88de836700e436741af8072169a0c4c0390365060601c88be82fb00e4410414d8072186a09bc039071504b627290a4825300e430f83db0bbe32e426e8d1f1479033616c85130fd902c622680b1000610e2058c3f1089a10e41d5800720e502ae01c802b00d60f548d6843c811700e4242861b0b7e022a04cc03908aa18dc2d583a700060fd41f983f10e2608fc30d85b901171a6c351807b854e2d42030c85f20fa11ec13a8cc504961acc87a404580d2068c8b34039837606fc01c80ab008a006c24d8bc0808b00e44c3807b020a02ac0308069000e000c0458045087e00e40df81bb037a2a7c607811b023a095c15b83a100b22ed40e68bab14f9018602280ab007206e40dd817102de018422a8098815b1a045e3408b811601ea022c039016201144c381368117018491240458072261c3488045016202ac30a8607037e06e40dd808b13be14ec05680cd031228d44d88075121903360df81b9037606f40d740ad837e06f405685ad11ea06ec0de895700ea265a056c12700f5022e30386190116123c336812c808b01ec0828039008a261c5f04045825202c41d880450ada0334045817d0c0e18640568493025904a6058812900c2303a066c431015502c605581b9037601a40b880b1019a018404c412d83760534477807700ea270a066cbbd015502c60558069037206ec0b780ab00d204b42b68a3b08da06040008029019a011403d84c501621f1c555827112fd0606055803902a3007c4c6412d82a202aa022c045007201ec0968105130e338a096c07b0256144c0db85f108da02ac096806d011601a403281bf037206ec0de85ad129625ac474895d02da01cc4b08bc90302091456841b7815604b4036808b0072144c0038af500d2019400181bd037e22ec1c081bb070a0dcc13e8241164a0b5c1958189825601ea096c07b0256181c30c812d036e124c0c4432b929a23ac4b8897312b601cc6374189811606f401c81bf1176144c05581b903760e141b985f104fa05c4195911d09ba16641bd818900020e941ea437b8c86448a0c4c039070206fc0dc81bb070a06f41208b2505ae2534475897110ea0622195c1b9037602ac0b7809902e106de05581b9037605bc0dd81bd00f606e419581b7026a252a0dbc143007201ec22a81350156277c01c81bb037e126c20e807b070206e41bd838506e606f4474896f12ca1e2c2ea8075036e14545f145ad826a01ea195c23f0071079e31f88a0825b06fc0dc802b0072144c57a8619070a) (ReplayFast.packedGroup 6 0x244e2b98ff2838b0c34597403392260714492803313012c9613a8b248f771eec09140b98af2053204dc73b01721ca41ad809a8ac71bc437b85632319232e39788cb0fd92dfe3238b6f805a2d8e4168a0f85ca283a1b5c3e9042e22041b5466d84262452319cdc104ae39da2b8c5b517fe19b20f0c01d0c660b24897857105621f640f042d185a21cd2142c3e3050a44ac1dd4b5f843a072a373c6e70ab905fe1a1817e96ab32ac2644a918a0e2a42537c3e314dd1c0e30887028e930bec3a448a180ca2282411c477104502ae24380aa808b180c02248c985ca47fa0f3c1e7119125c600e897092eb0fdc4ba49ed8c6a27b2120c36f0481011e28780468cdb00b43364b47862e472259fc35104b9099631f826495f70c0457d425b8722096a1c3c4b5070d2a7e00b8a9e86bf1b0c1af42038052080a2a7c0130a9d186e318861a81331a0c04c41698c6e05a258ec2cd2431031600980c48fb30bec3ec47d18ac21f42517c5b9145d17be3228b1c86c317bc1b04531804e14c22abc681221d099623e846704ca05542ab854d2292079a224ca9b1545079e0f380210b5611242fb854d0d410d2e1c6834a966b21fc74e405981c60e44006805900ce462a48dc643123514ee29d83a4965b090c11e82fb165903ee07d80588f0b12c424944bf897e1e12593c55b097a0532592c2711d010b5e1388e8281fb0f8c10a825881f705342af80fd01f60aa416b427f86f209fa58fc21514ed2c5e1098a7784ae29da587c1b709c12c362c6814c9617179c8594b098ec217843ad4aff86a2010257dc2a322c11afe15386be8b6f16dc2ee814c95bf040c7bb4ad78942364410a8d8495a3191c29b83d2959b270c2c3814c8e4f20b41728649141d142615884e109ba1c9c39586410a112b2e2ee85410c1216723ddc7bb09b92b2616082c7026d28ee00790ac93b30b34159856b0a02154c08f84ef13b216ec8c246298d0a163c21a415b88ee056c57c45af8c6e115448e8713072d1216242847f029a158c1854397934a2d6425784c484b7019c00c8155164e1a32119c13704b608cc0ec4005872e28ec1c68ee5000a0e4c77586c31dde00e476986c51de23bcc1c88ee90c46002c31482cd13be47a446a82b31d820c3418c8573026e42943ea843f0eda16bc6e64a3b87263bac77986c31dde138c264c2cd14750e5e1c98eeb071a3b941c78ee707223ba46168c31020e3b0430e884304da2b2426584e50992317c86283bb08e20e5a564c38d1dca0e44774800b073e10fc2228ac91b9a323c0c286052392099a564c31b1de52afe011806301d617b255bc839179e20c48308ab383da2aae44181ca954f09bc84d8abc954700b43258206953f061489e4a898b2201b421b848508fe137c27089010ab217040a64a77947e418c87047b18a520b6c17947af8f624324850803d02721eba48dc3f51235018623d80030d06260c22a83dd00c22e8a03dc76d0c760eac291807b0d3504663b6811894df0ee43e2908523d5086e068821b01a529b600186198c761862381c02508121c0c0a380fd04562b9a1aec35d15bd2976905823a832b000c0ca4a4b8012189c1a78d128b530ab48e144a19af23e7410b8f86872f12842d48396948f39c41098d40870f012c1c3453b8c06184429d4a458bce28aa521c6850869239e473884a947b11340a64a3b8c6a43c24d7c9af225d28d610a89149463158c284918d05611c9e15a81430e4d28ae3409176943f10d41d283da94230ac4507c3310569282e245868a94131a0c2fc49ef8d062262058c47f016127b631686230c42187c2528a4293d71ca4392835521a10cc6904820b189e0cc24f1c6310d15277e1628aa0837b18cc00e81bc93bb061451849d989b2059c08f49cf80d60e024e1c4e109be270629989bd89ee05324ddc6c1009a1c524d8c01f0c7e26be16481bd05611b3e3a786ce935b0b948cf49ab82921bd24d0c4af097a03424ccc61d08f6226a370c62111aa0c6c15b86e0932f0b6c42d4991905a0b9415a814323fd23be1f188ef1531246e31883d907ae186c318891a93130f6490e83d6930f00b4332c6310cc9140e25b850292ff0e4c4bec0230022463a4bdd0eb08ae019c310843892f3144c1474977914210e24bac027193217a41eb49738b8214424b8c2c9225e00341588623037925be166896d85660ac418682d90c2d25ae16482b3056218e40de4969859a20b24b2c5dd0b391e1625c869e8f07018c5b7474985ce088c09b424186e20b841204469a09a0d7e362905483fb405c361901083eb25a40fe861f03ea45b20fec96906be0af40fe878521a21e0c30082e508d219bc847874483fb1d240fe89dc8e9344bc1af896512d21d4c3a4829d241e08244a8801d03b125a61af82bd04b9259618a813704fe0af616e82bc9047208c57c408584620212403c06b100d258e8f48025105a1924172920f056a0cc4105496180022576323853712b7138426e895787b632e42ef85b517fe05324aac33502ce47023a3c7470e45246e2f28502922f18c400a8a23161e0a4c2d985590b7a179430d814c8cd70fd432186310a6e0f641e98001122e19ac27043a18c660e848a141df871e476a0dec34f03c2077c17d81bc853f158c8af40b98c82429a042c6450f4a00941c6840b002a173402d84b9123602e4042829e840709e4101493d88ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9454bc2d91751264659e8a688e5304c40718bb9144e18dc70c8e0f0c5a3854294872f06ca34ac0128ba9048f0b640e841c38c3e0094106820704d60adc0e182b3061a091a1b2c21d07d22a5c55d413186ca04c431b8e0e8263038c1b28727005200944168bb90d8e289c15b82e50c5a18dc20a88c91c2a34ac2aa821d16be0fa43f790850f660eec01e851302610d96071896306c904ae095803c86cb2644071882d056e0d943168729020626ce6eb8a1b1a491ca66f58a1b1a4d1b5e26c814323a50d96071882d0dae045c172861f053e1c9c01480070c6a18b44648c1b0aaa0d94394499189c61b5e071862d09be18d44c840e38d92038c70086371bfe0f8c36b8e051c1a26cc28988bd09c62e2c5fa49b38c6e37fc26e8b2309c6342470146d7820a3732071c6c91366038c36b4a019c3e23be0828dd08daf125c10a87f72192072c15b82b31ba2389c18d81031bc905be30f84e102861c8a071c6c91366125c3ff884304da1b5c47786d70d9226cc24b87ff10862ee431b8c0701c638642948a2681c7085424b86370a2613843ff80830f6a210c32781c11b9e038c695823d082a19b41f4803d056e04bc1598a531401038e31b801102de0ee460580e308e63842605c63708f636f20b7c6370022144c30f84dd09ea1b1c32791e90e8a1ca46e784e10e4617840e0862307ba0ecc605800d00462a146de8c0d0566045c0b78de32306111a606c7551c35302e26e84f509c210c48f48c090222050c1594c09800e065457380f90475301e55d83bd1a56289c6048dbd08ea38442458c06981325fc603c1031bc51b5e36489b30dae2ff65fe8c058c6e384a5fec105144d1b5e24b87f710da43243ff826d2202085431a83e322d2072c1ce865f0dae38cc26387d28d9318b45fe862d0d9130064bf8d3097c7418482e49b397c618b416c8dd71c7a467c4d94bfd8cc62fe60828dd697c70b645f18e0d233e2fd66f08bf1820637325f6c2bf026d2f8e16c82b5061a2ecc831905e97c318dc69549738c3e25ca5efcded020637624b9c12102362ffc4b94bdb8a2607425ebc14713112f5627188bc979b08545e48ab7108a23ba5e5c21505b624525decac915412ee631a86371c2d2ed631a8d329763190404d475d856a2fec3ae4047859a011a5d6c003063623542ca811302e92cce1158202962b0b146694abd9bae14a440b856d09da0c6c71e4ab588f6238c3ee4a7d80da0e02514c2710efd13b615a84ed056526ce0818dea914714dc09446c99bae040c6f586891c79198e3168e3089d3110c2748aae89cf139c1f0839c8a3b2f2c759851d20522ef460684750d922ccc4d988a31a2e346c0818105156a31dc0c28797002e1eec5dc84e307ca198c5ba83b691472f2c759826f0a3a40a445181ef05b22ef46068475056a0c341d681331a35228e5de8c0d17963acc28e902908ea1ffc830884321621eb41de842509a6144c2b684e118ed14763648b3317963acc68e88a3087e28a4013802d1772345c1378bad156a1814128851c9147347453e8d171452009c5dc82131a36000400388a304a21b245998bcb13662eb40828ab518ee06145da87bb06fe138c91c885294fb00b4514cbb10d922ccc31182ba91472ef46068d1d1366187c4518d17005a28a2451cbbd181a2f2c75989b31a3a187c55e880f1012257c8648027162a2ee2364cbcb1d662ef460689b31a3a11143648257114640a40138bb914fa1ef45eb48a39a3a095c5de8c0d136611145e58eb308ea2954210830d11462122364c6c91a2e2f2c759826f17991b265de8c0d136611145e58eb31a3a2f6c5ea902908ea1b246654bd59a3a26cc5de8c0d17aa2f6e30f820d040e09ac5e6cbbd181a26cc2228bcb1d66347430f825707da1f8c407847512be40a25e5cd1d0c3e2f2c68b8029179a1fcc4078bdb1666332c4ffc9ff07d92f6e5e58d170052188c83a4bcd977a30345e58d17005226cc3118bcd088a41d45994bcd84da2f345dc8bbd181a2f2c68b80291366187c4af839b07ca40a25e6cbcb1a2e34743118c3716662f34251c61f0fe6203c66584a307d92f6613583ec9797188c5e58bb9186e2ccc5e68bd7901e1fcc68e8a4d84ae29325e6cbbd181a188c61b8b331366111413690b1073e138c211856d16e2137c63b4bcb979640a40158d1d04262ef460689b317aa2ccc8568d1d13662ef46068213179a2f5630f8bd1888a404c6654bcd802e2cca5e5cd1d04262f244d983e5108a20e4534839d0fa6144c27184c709ba31da1e3c00f03d102ce12b80dd162a09bc3f787f321f61ef41e380b2977b2ef45d84bc9a2022f3c5594bc1910607b25dec48b18ee041468d4bb98c6a18b46d74bb5802e46725d8cab5175b040c68d433180520cc25d5c2b720d625425d4c61f1421033630f802d05ee033409447ab80d20362180c2fb06020ac21ccc2b70f560e62556c4e3155924961b889248f4b08bc3d24ba785fa480a5b7c065232107a61c891c682bf07a406a80011a86057c04f46518c3e2dba2eac72f0d82194217bc02d24120bdc2ea4ba58c9625d22f4c02d0c960f5c2f483d8974711ec0284aa195420ac45d0c2dd026d2e7e2398050973b0ad43b082b3067a0be409b4b9b995a10ec22c814c972f2e642b08b93891205325c7c237026d2e2634280929303085c51f4925855217b2183c30718b5) (q (ReplayFast.packedGroup 6 0x13740b787ef20c2125c14fc2d905620a7c843416f83960adc15882b313da05ba2b3cbcf2202159a32bc6511c0a341c45189610a6e009c26e8d2909c6286c15b91e902060acc42981671bc1171e418883920c22f3c2b340c7820a031a2b3c215043f2aac24b40c78ca2373410a84e50d8621e43e9865722022f0205fc63500aa21f4364821f043a083402a80bf01c6031c31b861f004e171c2b3826d06c60f745eb8ae68acf1b0c30e421f80aa02fc36480e3043e19742b386370b8e009c30f86a704da0d8c082810707ba37241ec8989011e004403486110abe23b2353c61f0fe6222445981cb1106232a32ec65b00a9087e02a821f0cb718d443e421f80aa18dc10f85c7820a373a10fc055043e159e0828dda843f13943648bef018f04146924055817e18dc31a86c901c6301481d8e350e5e015469783eb043a23d411d865f056e22a444482b10f6a0b646ea812b0fd9015671a861f004e031c02a83d90a2637544c48b870abe381432d82f70fde0b6445587ec80ab009c71a872f0c9e188c1ee85670cbe2224445826d179e0e7432d81cb09c6015415b86d9043e2a2c2e382b2818f083410a8e05154609ac30f82f705b237540138e350d8219741ed846d011e031c6e081d10fa6074e09a81d28cbb2f6c71a465b83960adc0088972847721b486483eb043a22dc5f7421f8cbe222c5e781cb056e0044091416d8c3e231c62f90c504a211b421f86a109760f5a05fc6c901c61ebc05f8c0109be144c30f823b043a08540b6821f05b20bdc5fa421f8a2618d432e41c38c3e009c0e1416d81c6087c30f82d905ee0ad4694816d011d087e10f86c884771b243d780bf1802137c2898635047615f432d865d83a22f7a32dc0e30c6a187c16c82f70cba1b040ca8bf48477300431a823b0cb60b6415882b70cba1b04353465d9bb20b6c704465b8476038c3d785330a5a053436480bf1802137c28986370c6a196c5dc8dd91c1242645e586d30ffe1fdc15b825104da432443682b105660d3c51782e712562e9c17d8715073610fc32e471597720f741f5805f1769196e39787ed115222d4864886d2202197c0f68dff07d6072c69482b705620acc39a91be8477038c3d786c91802144c30f82f705b2087e0e886351505070e1fd83d70966087a0cac8790fa643248808ab2817f1b2432780e30f5e070450280bf09f6376c01385330a5a187c0a6801107f60f5c0ca84b305ee0b8402d8103045e2c546f740bf81c6281401387af017e138c299852d0a2618dc364861f145a1cbc360823b1b9e2e1c6ff82f7019a22b4454907d10da21bc38a86db056e070c3b282b30cbe196c0088b8507ba1acc0a683d7096612b454b423b804e14cc296861f04762af41eb423b8a5a14cc05f8c0b0c9e070427d8195877e009c299852d029a004404784b300b60654180823b02220dc48db4c0b8d821cbc01384e30c3e0bdc06688b3115209b44378657073e0e7436d82b7087e0f743b282b307ae00445c2814d096612c454bc05b0fb21a82516c6c901c628143d785330a5a18d45dc8dd9145a382454b8a87157b0fec55e4c0793ca2ff6256846a952f0efc30f863505ee02fc54b86211c822fe65fd8762952f187c17b85330a5a18d41578a97157b13ec0a64a97804e187c1eb82f705c212cc008805b04562a847204a2d804e138c0f1821521322f2c3ff82b704da0ac4159839d069e0f74513c2e7174e0bec5734a0589c61ebc28986370c6a1b245168215140a289c5dc8dd91a6645d484c4a278d922e1c51385b11a4928b660087af09c6144c31a8a2d150737640818ded0d123902516c6c90c6e038c30f8a2d048f091c17b4a2d945a37fa3d7c0e30c6e18d4364864f02521374270802d004e138c51887af1c1237fc7058a2d9a3234a23d7c0e3004e18dc31a86c90f5e281670c8e3f1a6a265e1f5839914351ebe36482150c9e0704071802d004e08f431a899717723764699909907d61ebc3fb49978d92085431b872f1506265c6e78be105b619b415b82b3026a294c50249978d8208542d889971a491e6e2c185790f361372420c2150e1f09bc86e418f858a13ec0c746638fa614e68808a2c81c71ca407186630c5a2fe2071c72901c614e43878841180a289c2908a9705ca18dc70c4a9797520ac401282b717c226ce5af892392462aea420c70f0a721ca4071863507c621047198e3f05ca37645d48cf5004a20ec699821d0f5d210629c872901c6210471a82e517520ac401282b71a5e286c5af88f521921b2c43c48418c9e13940828ddb05ca2ea41588025056e26ca387c5390e52038c7128e1f0c6a18dc1728e231c1e2ea415884e5004a0adc50d8d2c8a731ca4500872917fa1ca4071863507c62af41b385391ba90d9e27283668a731b0439783e3020a14a41758365108234bc29c8025152e1c3a55ece3310fb04146ec472981c604c43948635157a14747118e3f07c6376429488f110fa22f43f98889087e138c26e84df0bba1504900855b0cba083410e8bb5004a2b9a32ec1cb0392197415b82510d660acc51786a0957b04c455e8c019bb6390c08186891bdd2e2e1f188fe957b18b43948abd1bae37441f188f10f6d2af60818abd1bca1a247134abd820618b4360872901c614a45c5848b15de1edc7158843157a29a46008dc2971737ac1f1872f11e20d944598d270fda) (ReplayFast.packedGroup 6 0x48408d91dd09c6478c2d880271ad930f631781de987306dc4e145c5871e1712446cb0708e6223206fc7ad210a0ef4239847b1e66037c72d4c298c3a09b41c44a7598523592387c57b17e5102645186d310aa00ac6b28f2d1cb6102410b870e904f15b47f944098c5a3cda202c4090809200661a8f2d0c9e30a46b285311e622004289852f0a6a30e426f84e31886209c799873f1879209e1c98c291aca144c2718c4308e62c1c41f884520fa4404473843f104e3cbc5ae8ddf186e288472d482794ea209a621c015187b485c7974c398ada163c8558f329003137459184e31e6611cc40087518d163cba298c3930da6191c29b8d070a6218ac3a8872a986b30a44b18d64985330a4617cb6d1e6930a66138c2f1e5a0b9415a8c290a2630c627086d709b930a66178f2d184e30a47988abb107e41f417282b5061a1c9c01487dd1cb530be6148f31185e144c55d884522022602617cc291e623cf45918f33185b11cc615c271180130a661388550c8e14dc6838f2d09ba255c2b6802b1cb63cf45918f3314b22be2613cc1d1e761b1479a8f3d184714042644c218c761a2a60ecf3b0d823ce260dcc371ad1280e0f683e3140508b609b822d05cd305e1f483eb1c1d30560a48120981f11cc3524c0d8bca18442418540981714b41c24a2984ae28a2602ce6b08ea3dba600c3e921061e82553c257154d2fd61fd814c8e571c8c71c872a97c31afc3514997932e2e325edcbdb17bf01b42d74a1d8d0628725edc341238118861f8847f01622f043104bd79b12369c10a8d7e97270cdc65e430b8616160c26f427f86a209fc18e4413896212ec20941af8c7613f45bb81af074d0cfe31b868302d208fc19f869e8e2b18dc24046218c420eaa1d4c3a9075e12bc38a44818d0646e21f9c48117250cfe19f828c823b007c27f828f07520fdc00f83f309fe14cc1d483f1077e0f144e1814d0b7604725e0c001000610e431283d69773328420947c384e21f0a16bc06b04ea0b5a544c06d0b222a2421b4bb597d6121c4de862515cd2de600d80670f3d2cde2bc8b7889ef13dc05c814d155613821f9c4f107e60e9c1d480011a3d26f64de8bea95af3c54788872f1e25270601383d4937b18944a144858c8e121459b499780022bd2413c5591379114e296853308a6265c5da8621104d265e296847f1382265a413c5330a5a114c5da8625104e0fc456b8b20904f14cc2968453138202e44134bb5816202e421a4b3f803607a2593c3f900d602e40a689e5086d2bb600c81e89513121c5444ae780d600ac10d8b2707ad2b5e00083aa947b18ec85185b919e5234e1f89163074e00044694a2587e2009c5958ca70c3e234e2568b2081571a14058802b00d6201c2438ced11a602ac2ee859506fa187c59585b6880b10140a6473f88a613dc314873f07551b3e26c8a250d9d16de10d810122ca0dc486a447985b6185a229c453147911663418459089e16dc23c4abd8c86184a559c62d0c861ae45764ab1829a13e43b986ee874b1a0c04c845501620e9411f843500060efc4c1439788aa18dc1cb8a70955717742f28434952f117c20280150b952a2e1ee847c950713f42644a75880a0eaa516c33d12a1239e473914e8fd314dc9148d068ba31acc8a4431f84de1dfc86b8617038e0c7c3ff8343216210942e887e89433007c01383f7165604448814a0f8c9613741cc84e087fb190c65c83fd07b121563248d070a6e0e6426e445b80da164422d44a195ae128442a821d1fa528160838f5a93b704147804303820a3b0a08ec123060604724e8c1051da1265e26f80b98b0602e24b9c459089e0532495c105020e3b0a476cef902063d4a465c6c11d5922d60838ece90ab084c2504303860621521fec3fd0299014e0298808844b088c11281369167095c5e78a18915b040c78f48a98c9600b415b81cb041a082410382e104f22b22277c38d008e143c58e82cd186e0524277403784ae111401b83ec8423096410881d0913f3c242728f0491170e7c3fa8833056e41f44ed4037901e20243de826d219201f41cd8037039121f60e687f50fe6138c85890cd09bd1fb60038a0e8f5f147c44347358d821b1480644698d8211a238ac6211652123438a889f09bd1c565cc856102991b662f18d428da7009c45146c981de17b2180c301171d1a9e0828dc88cbb040c6ea465b9bc6195e0818dce8b8f00744b540cd91560332191c2bd0c3e0c8c164912f167e2ac22b8c0bf0c46187c3108a75018e37dc0828dca873300b42b840c7817e188c30f862114ea031c6e5429f85b614a40b7c9d11531031e311861f0c4229d405f8dfd0d12040c6ef40bf81c61b2431a80bf018e2ee43288e090b8e196c71988a30a6e009c26e8bb509c60cba063c637018e373c0b78105180905be063863701c61b243278635017e19446ff861f1a0e228c4b08537004e13745f0816f053e19b20b7c2b705620acc16f885302ce461a063c0e30d9202fc32880c702de37346ea88a30a6e009c26e8d2509c6265a0b7c0e30d9202fc0638657042a0e640b78027114619740e582b705620acc04782d9061a040c6f480690c2e370232ec0271146195c3f787f120c241f424b82d9011e0ad418681031bd201a488b8dc08733159c44585c7042a0fac1978399116e19b463d87ee82df031c32b82150c6a193c30f8d2f0a6e))) (q (ReplayFast.packedGroup 6 0x35e0f68883152500e62e38038812f00744d7403981ae3ccc01c811b1eba3da426e84e109c606fc7a1823505b2025c7b5821509fe280c7a8409781ae3da401c823505be0b8c16c809709ba13840df8f4309ea090415b82b3061a3dc4587840d13be2e3c7b4803909ba13d40088b0f13be04dc07c86170e9509067b4803909ba13d404b8241081a2c3c7b842419ed200e406b823505b23ccc26e84e1037e3d0c48a820d09ea025c00882df05c63dc458789df026e475c07c811100b6008c4b68e62846b138415a81430a11025e7b480d70072137427081bf1e66025c6b641bf85ca1b5c15a40979ed200e426e84e302363d747a1823504262c1446c8831056e025a06bc0d700723da426e81bf046b13fc7a841bf9ede3da401c84dd09c6046c7ae82351ed60f8c0df42359ed2191411a41bf917a14a476340d781ae3d0a0b7c2b1237e0aca06bcf6f01ae3db4360824081af3da42b5803982de00e417280d682df05bc7b681bf085e3daa2ccc2e1174105be62980390a26046c7ae8f330b323dac0b7872d136619ba396c2b7105919be4b18d6c82df16647b5816f1eda10be289842f03a23dba0b7c16f1ea216647b58f330072144c08d8f5d1ed20e4c27e8a6d0c7619bc4728d6c8cdf0d9439689b282df3dbc2cc8f6b085e144c08d8f5d0cde05bc7b6467b90862a62337c5130b323dac08d8f5d07c63da445e84e309be132456545998072035c17281bf82363d7406b80390c8a193c7b481bf046202147a88599094a18f4608867a8c7b144c1ee8695117a1504271920c8b33046c1478f68837f3da47b780d71ada0c942cc8f6d1886144c0df459993b23da22aed0cf194a072a0ecd0a309be13240ec442f85b2035e15882c901ad08161028aff0cdd035e7b482b1056e00e4289811b1eba3ccc06b8f51085e3dac4d98d6d004a2ea434540d79e660ac415b80390a26046c7ae80d71eda15747b589b31ada00943938f6f0d822bba2aec2b5061a0ac401c86450662398c289811b156a3d721d1c4df0f761d5c2dd859c837f046c7ae86c11321035e15882b7056a00e4289811b1eba06fc7b589b31ada009413e8ba90e4e3da458583a301ae1bb43ac8f708747137c85185dd0b72456a0dfc2b50072144c08d8f5d0c8a343c6b683e51ed20e4c08d8f5d117a138c7b8890909bd00e62ae80391ed63d0c28981bf1e66046c7ae83a312d506fe7b485131e8600e47b5855d02363d7410a9169024a3d441f481bf1ad90e8e00980211ada3d441f583a28abb0b6415882c902363d742898f4300723dac16c8f6905621d347a885b11ed2234c7b7803905b23d0c15885131ed6046c7ae874d1ea23ccc10a85990aba0e4c31e8af291a7144c01c8f6b05b23d0c08d8f5d05621d347a88f33042a16647b68b871d8d16667b482b1056e046c7ae863b09fa166400a81cb124635b23a6c2b7153220ec86490d905923cca01cc0391ea210be4f18f688073078401c4247a10a41841dd8bd303d900e67a18f33048e1904289811b1eba3da41c98039085e0bcc3a68d6c807300e47b68f6f0d820b643a9d0e705691d367318c371452379a3a5c05b0046398a123cf69046b184c7b8403980721894320823501ae3da47b8887f0ebe28aa11ac4c91ee100e61238f330a263da408d8f5d059600e484782350566008416c8d6d069e3d441f28125041a076c19986130639153e206814c848f3da41238f6f0a6a18bc1c9862b0a02153a31ecc25056a1c943a9921e8a9f44e426f85b90e961672123cf69048e3d4427e86f90236137c5418aca848f3da408d8f5d0a26091c6b6828f859a004485f4247885e0b64913411b9ed20a3c507828f0c96046c7a88a271ed63da4289853702523db47b7864b048d0a3e7a18f6902363d44513828f0a9e16c630f868a8a9f14dc7b78ec705b6144c7b58c5d025314dc299852d0c7613f451e88d30299046e5138f69072a312408d864b005a16c40ea81290a9e2e042b084dc8b63046c6248a271ed214dc7b78513005a192c7b58a1105b23174325802d14220b841c9863d223e0b2c2b182b3066e1d3418e411b9892289c7b58f691e86046c630861f0c8e3dbc6338f6d09ba138c2d88d6d002626ba633cc610c8e187c6334c69a2ea249a633c4dd09c20b2c51882b30de21d3c7b84c619ed6137427084e312ae009c0158d6d1cc609dc632411b98923da429b8f6f0236314e00e80388237046c7b64c499e66289c6298c490c3e192c3238f431ede1b047b88f6d18c23b1a632c32f10ba1e82630cf6f1ed62f2c15b82b118b71db42b14c499ed2312442a8f6f0d823dc48be8f6c98933da45138f6b1e86085462484dd09c2138c4ab80271ada0fac1978a1b0a0220c47b688810d9b1b3432f4c49842a3b1c29685330a6e31247b78f6d179642647b882b70ff61c3c15882b320fa053462d830d1ada445c01383fb1cc6316660583d698a7314c32586471e8609047b74c539ed23ccc5138f6b18a6283c01688550a2628447b782d918b231760e88f6c98b700c419289d898b345f47b84c53944e3dac7a18c4d842a0652624c5130a6e2e1c7b74c4393c63d42513cf69157a3dc23a4c2b712d9090653d8ec683b316e42ce41bd859618f4847856304821d2419b82b282430ac4159834f144d046e7a186f9071e0074164912f05620d3c17381bd06ee0bec17e8f6b03b2) (q (ReplayFast.packedGroup 6 0xacc15b866d146a35c25e9c393212910267978f3707261a0431584091e620f8c53ac27108e60ee411bc89d107e0b6411b44098da629d42044bcb8072184c3968f5f173b18b4340827108e61d0c405884b049e43842108425061a094421f856d229221fc35d8b9c977b09c4870877f10160b648428cb104692a4610983e513ae2f2447888390fe62c1436881ca8e87205487b440b93c23d12168c40b023718ec00f850f02362c741668a9105a21d0a4cec63b12ea046a07ec0fd133a27425d0c1051a9d2e3e21f85cc970f1b144eb440b8092102c08d40fd81fa26747bc8b7b95fe204e27f881322492bfe08e84ff224a279426e85330b392bce318868b1ef128f627e8b7719e628f44b245fd85b217f2565c2d9010d23964728d74944f0b6c8b94a038eae3dda4ead0ed21c1270626f89b189ba26be2b685132155267612380fc825304a45bb4247871a18dc84a40fd81fa091c7ad4991973e3b0a4b5c51f1625091e07e89d1048d24466f58a211476399a484c44512bd091e07e82471f09239661b8dee91b308546f548d389be204e56584dc892f125c6b847d99ebe1eb48428779973e3b222e2c00f0b891d2e7228dc9186e353a123c0fd048e1d2c7a6475387d62d7c10e82b723c91d2e79e8f7f0db63b443fd8bcb04e241f440946db9da22dec7bf4247807203f436d8f4d1ef20b6479e824705d71f6c7b3827108e61572123c2d90c5a077c12382c11da209c41754247893e275c53d8e45048e353a36dcf4d244e1d4c160c6c11f05091e48290931b9108de15a907d13a904f65ba888c81fb03f479f8247027a3cbc7aa82151eb20b643ec88d31ead03f6123813d01fa08dc79d8f4b1efa085416c87d91f021b0c42d423781fa091c09e8039058208da2fec2b714690b064f082d9151a0854362885a846f0b6479b8237071e3cb4362849f0f5a21c430e8e5b20c222148588681123e249c79c8d6509ca1cbc2ea8a3b0db61de46ef87650bfa1d6207ec247027a03f479d8f771efa3d2c1c982d9123e3e0410a8a3522e6216c15b86d104ae25b46348def1cd630dc6ba40fd807204f412387d905820b6407e8f451e923d1c36088790c3a074411d90b10a26359c27084dd0ada138c21289390e7211b47a083dd138103f634082d90e9603f43ed86c11ef63d8c1f1849711e21ffa434ce611ad630dc6f2474b90d21d2c7b98f75042a234e360885a8e9718ac46986c11ef63b345e59173056e095c4b680c70e9639a2469cc4d14f63b2a434c38f072603f67b98f5f01fa3dd2423c9510ac5204e520824e8fb31db448f86350ac60e4c1578b5485830b647968f351e6e0b0479c8c1d0726127c0e890b50f5a396c289879d20c2249c6b28c3709c217f46ef42c18726247a123c13d0582091c3abc1051d9d091e39689e10c5a1b1416c87ad1156091c374c1051d89091e28f915d048d0f66316868103bd0b0616083d90cef184c7a243d987b204f22aec1ef101a1fec382881287b3184c1ec8f750d8220921ecc62d0d02184c264876d16aa0d3c8d38315026e1aec08c869b0fb2099c4ce867886cf00ac62c83d885d72bf43fd907d049e05b61868160827b04f40b68f651e763d2c7ac82eb1efa0d9c7bb82b1056e436448890c9099a21e21b3c3e305620adc46942eb85820ac415a830d063224bc14f906f1f010b063098f7682db04f401c816d1e7e3d041608f4707c60bac7a28367244e3d22175c3931e823cfc7a383e3123e3d243db884305d63b02160c6131e8a1b1479682b1056a0adc18c87ad0fa642145e7892f04821ebc0e581cd053e359c72e820d04ae3d246f0884706cd08de3628f2f1e6e3cc428f8aee82db05b411b429f8d0213241608ac90dd21aec08c867704ce451a06fcf2f1e62147c36292271e7203e406f8d64846f08dc14f8f551e5e3d4c1c98681123e18ac7ab86c1072608547a788cd10821eb43948e5f06d6306a14fc237053e1d5c434839305623d7c7b98f75056e1572434c7570d0218ac15882b5056e0c344348f5f1ee615747ba486990d21b047b18f7b07c6234e86c88f10fe521a63e9907f179e09bc86c81cd1526399c12b8d71186e1ca22aec21507c615723abc91f09920e4c2718f5f1ee621a4488429f9e6a3cdc7988393123e3ce414f8ebe846f08dc3098f52846f08dc3ab484787ba466a043c2b1056a0adc04342378c2624bc7af82b1056a0c3418c823720e23dd211bc2b709922b2427186e90d76236433b82371add1d5e3098f34827b0e3c396813d0eae3cec7a58f7d05620adc86c90c910f2247c3618f808eaf0e3c0b68f471e7e1b1415882b710e2221448f8c951e911d3610a838f1082233472f8de30e9700ac83a416d8d8a1d4a09ec72d02da3cec7a58f7d042a0ac415a82b7061a436409e87ef0fe237bc830907d144207b4735416d8e5a05b47aa8f2f1e7e0ac415b8bcb1d8505b6396838f00721a043a5891f0e9a3d1c7a28f490c561b0439782b1056a0adc47a89bb1ace138c01384df037215b43a7816c8e9b0e3c48f874b0e9a1b043a9474d9ef63b344348bca8e971a041c78f2d0c5618d475f8c1d14f51cb61c7892e8daf211c83f466f856e19b2284cba90c5510be1f4878a83b70af412e81da881b452c5de42418a3e29a20f6c017215906fe4d8912e8237007c58e82cd0a1e305201cc039020a3b1a07cc3e506cd) (ReplayFast.packedGroup 6 0x1422066c6c10199015612580fd007204541c9891f00aa1b047bd8b831ec501561c9891f036a0e4c340862b2296247c482805503e2142416c82dd0392099c28984e109ba15b427190c518be1ce421f892107661c047f98e6083e3009449087ad0fa61874478873911022f3c7b08f63116e35aa0e4c5a10c3a210c5cf8f6103a23d8a0dacf37183a3afc798852915dd045612580fd00720e4c48f86810c5612941c986810c56283c289802d0a120b642d082dd229614cc68f891f17f606d43608f7b022a1ed4041826d2162257c21f844500aa099c0e4826b03e22a6c35087710ede04dc0a68279038639a46b98477016e08741f58127007907261c9891f1ef61a048a581c91cd22be42b6876309be0c5427187a5065e35ca0e4caa3005a28ec031892511a104567bd802d1a3e1a043f9880f022a2a8c135824f061a0acc3b182b7036e2d7c0e18d72822b203c3f9914b141e14cc0168d1f041a332c0e481cb00aa094415b830f15420acc15582a9061a1a8405187dd145e39a426f8115215906d61c986810c56283c016850917f60b7416c8513123e176402a861d0f5a27cc4af88ab0882110c388861d21621f4c3d18a0f0a6600b468f830f2296099c340877d0ef606d4551844904d61a841278771061a04dc3b182790ada2be404041b58f1e1f4c3d18bcf141e14cc0168d1f061e452c133820d0392072c12a8253056e06d455082b304560aac18691370d4241fc3ee876f0d521ab40408c0b1335168676581d1142d129679b8c1d1e72033606687ac849700e42d3824b094a3ddc86d87d8894b169c7ad824b0b4e129407e80390c5a3d9446984e308e61f141ee83e51aea08c468785ef17ba0b8413586b30d761dac1418445233637ba252c0391ece3b442948b9f210a42ac3d6856d0aa60b02125c5a71ef2169c1258f8484fb08c48b7424b8b4e3d6c5e980fd0b4e09f401c862d178a00b45078a110a2614cc25282d9215205342d0824a8bb3111412b906d049a290443e424b85821eb430e87d313e63e0c6428c8911561e8c398871112be1df43bd844110e620a440e88630aee317c356907f04960954188427d987a18b45e2802d0072283c13e853305c2176452546158aa60c9c2dc859e8bb3283c29986151cda1764858921315f1176613a8477101e224c3ee880307da331418682511be21acc159830f0bb21a8230ac38f005a02a43ba895f088a37c430a8a6a8eeb1fcc45482b3063a1dd41934a4b8c5a42a455845a78e5a169c3098f771eea3d7c01c87b710861de22d3c72d01fa184c7a98f5f007224bc5aa847314961324271868116ba37a42d3831505ba04dc13386bb02312f4e79a86131e7926c60a683f906cd237e29488e6912f18dc345413188e62bcc01c40fd826203f47a6441788e6225a07ec0fd0262278207ec13101fa3d1420b8f4511be3d0401c867789fe26c48924417826219dc07e8f3f0072193c20b8f41170711cc579c3e30def0ee43e2883f09c61e74609441798fe0e4c340862b123e00e4298853712c2341c3f488a3046a10fc222800700560b7c4f68de10e8e099c20b46778262278409886771e8d04c657981308ce318ec28782cd02c219c45c186f6977b143c0238a9188ce19fa2f0c63b0a1e0b348454497899e42da218c1290a6e341c26e84f10bc24602098c131177a10c454884968bc317843954a9180722f4c5488f7f034e3d9a5e9c24702612f2e23a899d94b21092337c2d90cdd10c607e813115222ef44ce8431092f091c7bc4431807214dc6838c99046a13742b682d909e21cac2f0843123020fc43aa8ad1056611b415b84250cda212c8308496977b091c79e4a9195222bce098824713a12afe3618f82923700ac48d4ab788e60632548c131048e2bca4abce6d12ae35da0fdc9eb056904c60fd813113a1107e30e84d1083e226a528c61d04da21641b18c5f07660f220fdc1fb02623d6a4abcc371be107960f281ca9063432486c41fb82623cf40fd819d1efd07ee07e8131106218b47bc80391ece09c420484731016212c212824f0ada0c3427081fb0569219e16c880c8137026c27048319ef214dc11a84dd02760b642718ad107ba0e745f18830849314dc27084dd027646044ab8ad122e2180c013841a826304c41248302903f09ac55f4249849204c45b68039103e219a49dc3e30f4d216e10a90d91106216a433c039151a041415c8ec4903f0e3c48f838f0e46139436188370f5a41dc4eb844520c241f451081050e95092607e813104922db2391c1051d99102613884730e850926340862d03be24bc2618039081209243618b9d1ec50926340862d03be275c83b87ad20fa41845108b9d0fa62f3c30e826d1ec635ac73084e506c620dc1ee843f088a3794124919a881318b439d876d16aa1bc418c829e82632f2c09884091e691b4e2648ab7127510260ce8f7282632f2c07e803908121b4c0988f551e9e069e10a827108e62ecc2f987ff0a2642c4270856d084904c601c80fd179610243698bd30726247c098819d842a2ecc3fb909d21920c3445290d882630e4c01c8f7b1ec211cc1388a91177a35c412b8255026230dc0d382870502399c7658a1314b2066c0ce8421084a110c2b6857709c2219c289881f06222ad215cc47304e20ae452846d3807203f45e584090a6e2f4c3698d07046a0b644f687230eaa)))) (q (q (ReplayFast.packedGroup 6 0x1f4c58384cf15f11856380864508e61c443628e650f861ec430a47118c3a1f4c42191530a723992380c6430c8219147a08f651ebe39843628662894700e405484a30c82191438087099e961c1e0f88f448e0300e405484a308e619043808f770e0e1b0c7c08b55061a13543c847078c82189c4eb86a511c91c0605484a308e61c04138855d8a1e1572380c4730c4e275c30e86a51086454c6b786cd986e37a2251c6430c8219143138f411eca3d7c36289d709462c6206fc03100aa190c320864500723cb479d8f351e62037c138851f08e6219a30ac31f0a1f1c24383888c893f111412b898e85e724144344031807201543218031050e1b342878615051e0bca1a4c6c1093d0bce0d58645050219042398349138213d420b812b0d5a09d45098ad9026604d4179888d0df63d2a30ac6450502190c32086251e823d947628e6112da09bc16d8a7b08ee2ae42ba876d12a1143e30a86cd0c8619042878c230d5a14642ba84750a4d1b3632186451e7e3d3c11b8e5e86931914140864106923d2c7a486c1082d0d2623981ab09862704271841704e2284c356853917960c7c55785a506920a5a356ce6b0d8239a230ac6430c8a3cb47988e5b046f14e45e5884519c900c602a86430c8219143138039046e30dc30a80311e7e3d647618de30cd30b6c51440318c860a3c018465196ba138c4e046159e5e3cec7988ddf1d7e111446f45e984ae2c62018c627186e00c405486410c8a17a423984170bde111412b8b5d10fa263c3688f488bdf37b43608dee8bd3190c320862710d215d448245a79452095c56545a19e9e21a422282570992138c44542378072015432186410c8a08dc2878c230a3203cc29a85759eca1b047b1453588e6149a079c0f31eb1149e1f286f68a3335d43608d728a1f187442190b120b6190c3228f4113ae35aa11bcf2f1e5a3cc46b2827108e60f9411b879886632a1c4c485e50c22124a0dac2c11f0904ae3a08c33060a0ac202ac1b513a2015207ec7b510860fa410e812b157501560da833100aa03f428c8f7886d318ec2878049134a0f741b4451993c60dba198c1b513a20cc40da80550a32204c7bb4519866200e40da80550a320b0440987d8866306d402a833115fe280a198c055036a03f41988519130e015431b8f3d12ea03f42f483dd0e4635dc2938f7e8a332ef402a4331836a015431b8975066203f45de8519005a1a2c33285e91ade3dcc1ee8527843a096228ccaff1ee90cc602a8aff1e69092e4918a5e836b091c02ac1b5060601520dac33100aa06d407e82e516c60ad4612802500520c3418e921f0496416439d8abf11d62852198c331036a015407e80390d022d8c28c8029020a391460c847514dd14665b18009178d0cc602a81b501fa04144878b62836b015419881b4894b00a413c8b44866300e43ab81f18d8a25aa0dac0550dd20154181805513a2015407e872d0eae1a0417b82d9061245f439184e50d8a1ce41ee810503aa144c2d0405580aa06d47a980fd06623dcc01c84a51ebe0f8c172847303e20ee2252cf790d020ede328830886633de401c82e51a1e35bc3968f5f08e61e640f8c83f05620ad483e830d06621f7473241b5836a3d6c0da805503e20eda0fbc1f71efd128e12b8868876f03f41b7c2e50e4e150c15a8025063a092e1b7837106a2090c0cb41f1836a03f402a885503e2092c01c82e5105a1c9c2a18235056a343c15b80290a260c741a88197041a072c3f79085110e34ec1dd43a3a10a1e62125c0391d8a0b943938543046a0ad40148a73063a0a1c730835104ea11dc55c8133142507c679880fd072600e417287270a8608d415a8d0f000200a490f85130a6a0c746b28e5b0e4a0d441f28475032e19a431583b709c60e8a0dac0fd00aa06d41728727046a0ad442a80290a260c347a78ab51cbd06d607e8039036a184c0f8885507260b944168727046a0ad4012891f0a262484464875509be138c1ce88bd04da3d846b583b31ec507c6309803901fa06d41c9872710aa247c0f841b58c26215479b8f3107c630d43d3405581fa00e412580551ea63dcc7bc8f77036a3d7c76483e30a5222f457784e30d8213247ba41b59eee0e3c48f8f750d8200b430e895f0882110c1c7891f1eea1b04340802d18ea31c428482d903a23b2428985270a3217c4435846d10ca15dc62f405580aa3e1402a81b51eb5094e4c88f4e83ef241430e884307263d9c1f1893903ee138c4ab84dd0a262aea0ecc53303b106d61258055036a234c2718f7f1da2340c7b341b581fa00b450882d9141e144c12580551efe07440da86351f0506d6507851303a218547c14055849603f402a8f3b1eb23df41c98039123e1a047c0862b036a3d941f188f115e6187460283b31aea30dc2518dee836b3d640da8e6b007211dc13a8f7d07261a0431582f704a60b745078533005a347c48f8f811d9e452c4ef8137094a35d4047822b0f4a01bc22481c305360c3c350849b0371129610e83eb07661ed4041803d024e02da1d9c21d0fe622243668b5e84a71a048a587d30f461d7c7f981c98aea1f720dac2f7022b0b74507914b13be04dc06681098af62e12079c6c11ead0336299852d029a00b4605827901e6042202ac3930d02247c12580fd00aa3d547ab83930c5603347a786c10f5a42147618529157607446b482d9004a) (q (ReplayFast.packedGroup 6 0x7dc15c8f4d0c92436c4b58f84857307dc2058039023600c412982b91efd0bce2398c5e85730ae410a8f5b04e243743388abe83ef102c374805505e6065408d803100aa094c0fb8f8521b61eb483086da8817046c0ca8f78823707140ca803100aa00e427985a1092e11cc36286c302363d243248f808237046c32489e082371b1430a811b14de102a30acf470c923df224bc1c500720154018819509e6168412986c308e6185410a8271176617cc24b87fe8c2b3dec2d8c16120f6489a2d0c6250c3e3cd42d08f450c923ddc36085191ee916867b982b91ea608542398271132a29dc14882511bd21acc233869e89e70714018805509e61b1436185a10c8e3d8c30f9227059a1c5c3b686f08b43187c28c8f8089e7065402a8f5f09e6191c0ca80311e6a07147bb86c11eea3dcc10a8b55061a427228cd227059a316a279cf450c963d7a205cf3f0c923d620e2c03900aa06540e2840b09e619247a28f41156e3b02279c039032a102c27985191eca2adc76745198072065420584f30f5a42148a986e889e71eb48428f770ef23d7a230c46700f5102e0e2805505e7192c0ca840a850b35bc3668e64838b0714129c195185d07166268031032a2a347b9419581e601540ca86491e9a015430f868b01e63d6c09e81c5032a01540798039057207de3238f66832b03cc7c2805501e606540fb8f4d0c9600e409e803105823d9c51e847315e63d6a0fbc039050a07dc20b8f6483ef0a14079803100aa187c01c87ad210a07dc3458252850b065407980550c963d320cac0f31f0a015407981c5027a08540ca861f0a1e0b020e2c0f31e7904f601880f31efd04c623690910e7103ce142803100aa187c01c81c501e619240988461034e0daa098c039038a04c401c805501e6192437c81c5076200c43138f4708e609c42ae89c10dee37ac49083e107be30dc73381ab05020a1c2808539027a284c7bd84e90b9d03ce0e280550c3e00e417984cf09e61a2c07944f38b62187442189911eb111863458f5485e70714018803905e62e0c23044a39e961b047a4432d87c6187449c84731086138c19644618da2105a179c2f300a90eae387876d0992138c51884f30de20adc34882510a46046425b81b7029a291458742f38c3e1db419341c984ae111444541c5850a00c402a81c50c92191c7a0819d1ec10716142803100aa189c312861f007207141798f4122961d7c2518f611eca0eac2ba8f630c3a1f4c43c890521621e8c11d886903922be21d5c3951ec21db41d58a2b0eb61fac2d042f39ec2189c10a82f31e9e2a0c2ba884113ae233443442f39ec2189c30f84610aea21044eb82f288c30e547b0876d09920eac51885a10de209bc15b82938e1207ca0e2c28500620154312861f0072192c14981c506d71a2c79f41c59e8e3d2c1b58f490d8242d443c890520fa1e7442f823b1bc2359c51d8e5d08ee09d457c87dd0d6215b40e2436b9e8e1db426483ab1462359c378861512a209d40438e5d04ae28ec6f042938072015414280310c4a187c1b586510c3203cc368861f132a1b3c12b85190bde2cac14984f108c230e2368cf7d0d823dea30cc6190e021b3c5418d688c333d5427e86191656006c6b88b171bd5194601c805500620a141b586510d8e1b047be8271132a085412b8def0d96146451d87111cd51b2e63286cb0da223d2328c03900aa00c4142836b0ca21c1c7bd8995042a095c2f78a3b0d5a1c464b686ff056e1c2641887f68e0f189430f870184e21852328c6510a323dec367c27104261e843fb909d21920c344528a928ca319446b8899504a2095c26485231a4e13cc18785330b0a1382328c21302da42721d5c76d0992138c51891cb14350dae30f836b0d160eaa2abca2503710eae3a68f5486d724144eb90770f5a41f48308c4d122235c2142c0311e6e01543128039050a3cb4325864922963cc479d875f08e6309c43c8c5f10de15b426f8a2b0eb2138c88a8f38850b00e40188f3700aa187c2ab8f31050a29d4616847313820f741f18d651e5e005427e83ab087e20040eb428580623cdc01c80550aae3cc479d8c270c4e187c43c861d0f5a1f4c850884306d614e46b28e5b186e377c3a884450509155e3238c270aad1856013876d099228c427986f112a20ad41868319049e1d7c4078a2b216215b436781b7084a0fec23683d48aaf3cdc3238f3b04e2189483f887916320c344378251056a0acc2ab8bab1e7115762398650827b09dc09e88228a1f0c9c2a9856b0ee62592267c553135e15aa251c68b1e9d0bce31382f285d7210c8588cf080630bac01c80550c86190432280311e961c1c7a040318072015430f86250c8a190432182eb094600c42678f651eee11cc1b48f810d86275c0eb8b8f1ae9133e267803908e609c42ae80de899f00e402a861f0c4a1914320864305d6128c01886431ebe1b145c38b191ad6095c49e8de489473cb479d8f351e62147c239827111ce2c1c45c843f107e1acc34f907d21c50bae02a85b10061037e13884730fb6187424888430e162c1a018c03900aa190c320803101be436c30e88431ece3de48a98f8481bf19047c286451e9a190c06f841704e2143c17540df8c863d9a018c03900aa190c320803101be128c7ac8f4f03e23d4a251c0390c82191425187010e121c0432086151cd63ddc29c884510a2) (ReplayFast.packedGroup 6 0x29c42368271007a0c540418251016a036c00b80a081c717ac2ca80e28bd71bb4071c0e30d962db2071c5eb00d616bc2f580e30b2b1654503806b07222eb418d91a1231d19be46a866f233d1bc64ca8f0681c717ac03586cb0d0a0e443788de30e12379419480e31a4d1c463ff8a3e8e13195c2448def1bd61c1e3628c4c8de317ac36586f100d60e441948707162e35a2383c57f17411bfe5e789fa8de317ac36586f104ae01ac1c88329162e26546b846f180d61a141c8848906522c5c6b546a788f6226c01e45eb8d0a1a9c503859500da17aa376ca0700da165434285eb86361bb42f587628ddb467c18d8a8502ed1a9e36586a7142a1b4612b83148d9b1d2488946cb8986066232bc64719d9194623680b48a570f9445344898c8633b2207c4471db50fbe13883e18fb62b1483f41998066054e0838bae807b1ffc4078a20806700f40338381007a066408380330d0a0e440a9810307c230dc77c8f191ab60df42368c2a82a71a1408183e1002e054c77c43e1872230dc08180670afe356a0a9c15315d1083e207814707dd03fe033868501fe10e421e858906f503fe033848907e60dec07f4199807a041c0cc8103118a019c2d78ef883d709bc30c847b0106111a0ccc107007a00cc08181eb04e2231403380710d0a18643dc88430106229c16683df07c2394478d847b016e0ef405a81570332427483f820f0d8203a429588610f9107ae10980670d0a0f9445387ff03d6078c46287c28c7b18b467c845d14e245242c486b9092900f601e863d020e273c32e463d807a041c4e7806b07220ca40818b171ab5186640787ff20f115fe34280e384260f9445380d78fe61ffc06b405987220ca201ec059007a038c2bf8dbd020e24646e0457f84ae041c62b899512323aaa071c033076215fc30c80e30c7918662bf80590572041c08189191e3115fe02c803d0cae0ae4059c1031df5016601e8107016601642bf86310c32370458b8d468aff36f45238a768167041c019868500b202cc3188be90afd18f600f80610f3d15fe3458650816700f401981030166373a2a4c2b7222502ce12b80b31b1e2c8c0b2c513027311ec47190e080b3016422a85cc80b300f408185a71b9d00f601e80590066041c09c81651a8e35246918a0d042a0f8c12b84e30a9104e60198059007a041c09c816582061b3431e4139820e04e40818b23141a144c27192171ab904e66d382b91a5d00f601e803300b2041c0818d3904261b3453b8dc0807b0e4433880330d0a052c365821307ca2f24422883907720e741cd846d09c610fc21c8a43000615fc4ef88bb02ca04e4091803d056e1ecc3f78a928d9b2c8c506851309c6298a365c03300b2041c36686850d961b4236dc5130d691b466978dab1b52095c4a246cd8ca218562808a0c85d32c8c23d827704ae144c36840598066041c17480590d9a163c27084df0f8e040c289852f09c6485c6eb8e5304ae09bc36889730c291b36081863d833a3c6202cc033020e0ba4366858f03c61a1444c84e109be000c0038559076218f42a081210c060162368c80d077a0b6441d884f05611b360818e5104de3c6410a82b907c607cc71a87f70da621b48678e3285d30ba41c886718c8224ba18acacb0ca50ba608380330d0a040c3388e510b1e2c8c1c08a0d0006001c2ac887f07621d7c3ac8763062a0c04366812b05d11b3637687b88ce300cc34286710d97163c591851310fe1ad63af87630d270c3455a4671820e00cc328c26f08f61ee429c82b7108a22543e984f3077a1ac43828e348c2b11b431442e98c7a06ee02d88190cf900ce08380328123121c5f580670056180404840ab8d0a201c2c4848717d600ac05581bb07a90166088805885af0bf417341e9802e07a2149c06b0b5d060600a879e82a7054c0c0423d8036054a0c0c61f05d2006c22b837d030226da0a9c0670c3e0ba4875837d02a62e5a019c293006608f432182d700d6019c30a8b90879f085432842d785ae0f3c0478271132a095c697840b8816444a30ac2150c2a194637f87f72192102c0e546158c6626521e7c6470c8638c4823825721c209c4405906115fa3c6216bc6850722117421c83cf14d502468568091043508f624b80338526163c27084df0d0a2264462887f0c3e078c30a82d7006619043af87630c320c34127880f04da1ee415b823c8c33163c27084df0ab21a1444c800308aa2aac39f423d8ab2138c2a08aab087e0e7c2798e0e8067078c2c7868511320b5c4e7828109c2137c2ac864d0f8e1c8438d82b10eb2044424d897323d218a425784b3181208f4019819d1b391856342858f09c2137c2ac83cb0a6625cc21a42938526425a216c027078d0a4e316829288170adc3dc4293885a0a4c810839104e2102c4ca8e9704ae387c61b891f048e366c81186151ffd0a4e84b8607072209c41498eab132a18cc03387a9123e2de46a38ead1d2618563658ac685271d2413884f30c2a019c3d491130526369a30ace31057215c22d0ce3109e7095c4ea81cc885b10b423fd097164614cc2c78d07141a1a1459a849b0d2611fc314442da12e23144e7842d1d322c7c6df442d8f720adc2168728892f040c782440b842a09bc55381f31c3e1ffc3fd8a71010641f423680b702ae445a15cc2570d69049610a83e91366220c09241f78236065402a80390816))) (q (ReplayFast.packedGroup 6 0xa140818295080a3c6c78e86c101bd0a5631681e316aa1db418c9227059a469c14a82e68c2f0f6430b8033023618a40818d568c2f0f6430b45bf8906190c1b38537037215ec2df86810eb22c2c3b046178c2e00cc61d811a8c2f185c55e8093147617ac019811b0206169c6ea46178066046c30b85eb0126040c24b8393186e374431ec1c917ee17ba30bc0330c2e0f646cc862984e2102a30dc9d71ab1185e019811b0126185c51d85a70206374a30bc033012617ac80d8393186e169c70e45f3871a415a2f7d1ab1092214486487a3149917ae01985c5820e046a2d0c02b0cc9159e23e84670acd16163458d9a8acf100c4da43978e861eb2029c05307d90d160828dd2863f163454241f38d02148c08c843f0d661daa049c31f03e600cc049811b11aa467c34482b705b20d141cb8a351d550e5e0f9831f0066024c08d919f05b2235415b8a35133e0d160198093023623548cf82d9056e1a2451a8345038e408446a82b70b4201942e2866f1b4d0d160498344863f07cc019809302361a248cf82d911aa0adc51a9033020a3c42178c8430f6d0a7e3598cc483e707cc17880330126046c8cf82d90d120c6c46a829f063e0e5c7568271173a07bc320906110f63aba1cbc0330126046c46a919f06360a7c1788397080b19045ce43978066024c08d919f05b20e5c75c847304e21b0c62f84d110190e5e3628825233d0c7e0198093023607cc17883d90d1230fa178c0330126046c8cf82d9038e0bc217ac7af0d8a2cf20e3c47504de0c7c4068135038d0a7e340876d053e0bd463542f18066024c08d919f11aa1a2417843458066046c8cf82d906890a7e340829f0eda0d6c3ad42f18c5a0f6434081e305020a1c1cb82f104de11dc46d43978d020b644a8876d068a40941a49022868b041423b831e83e700cc049811b0d1200cc0f989b91d4107ce0f9864f0066024c08d919f05b209bc86b87ff0ff6020c83e885f08f61f744018cc5016a1ac41a2825511ba474418841f3806607cc1ec901a83e7041401983d91e05024e01981f3012610141cb85670bd614d40818e4b0b0a394a2f5cea3179a3a442c2c9790249159e1cb8405012607cc2c285668b2b144c8938b048b0b278c29a8c568aff11cc37b4567812600cc2ca4397806607cc04984050b2a159c084857f0206394c69c8e4b043e13fc89290b10ada16141cb84228aff040c5e68e528acf308c2ca81031caa105c36086130c82395a298c6c10101101604984050ace040c3678e52880b024c5a181f30126159c2bf8027184614c420245e19ca6395c0e88e54880b040c61181e31ca6395c72a82150d820964138887907ba101443781210d022eaa2cac1031c9d15fe04988568acf07cc0498abd10ad0a3e34086350e01024e0498033051d155e36089d688ff040c6ac428f83320a3a202c2b1056a0adc18681cb21da093a147c10302c63562049c28f01250e5e2028b94851f0e5c0f9803308fe0ec414783930d0218b417881031e263c542a4c5390d821f4a28cc4ff0aad024e049803302c611fe08183cf1e21024e01981f30126058e23b837c81272af40818f0280932c742f092270092058c049447988e6224430c444fa162186211ec20d047907ce08381f3119d0f2e31a8518843f08543f987ff043d07ce0f98033020e0a141cbc47506fb09bc01e82e9810642c405b815908490ae631b83a683e7041c0f988ce847b003c2d98a230c1e179446b41f3820e08f413781031e3208540f9428582063c3a0f9c96d03e60adc888423d8d0218b40ef8496833309bc366416583c6084c5eb40ff8d8a1b0c75c40ab8c8e091a048d08112a500ce04889cf01560244019838100da396c048838100da00cc0b28f310122163c07f4165806602441c0806d0b1e1a140f18d071d7e3cec16d861710fe0c3445740ab80663304048858f015603fe27085130d4d02ae055809101c7163c27085331a0e137c34280bf88fe2cd41e5849b089e18a2055c033191502460558033012206642ca8f34815700cc04881990dda3cd2019c0bf0b2a02fc4e780bf0066024434280e31ea602ac7af81651bd203fc22b837d047a1d9c2368ae91ade30ac7b9416594ee084c1c18d6e81c700cc04880bf00d602a41c885a71bd2038c7af857f0509038e2438a70817f02fc46280bf0066024407186ed1cc9038e07186ed16f23d4a071c6ed01c63d7c03386850ace0c547b982510c79038e137842d12da15246b740bf8dda024401980bf0d0a038c0b289191cbd05962c78685083a09bc0b28de309c2137c1c084550a26114c2ac8003126a18a427b846d0c3623642f941658b1e095c15c816512323d3c7aa81398c8611fa071cde91cca3d4c12b826f05723dcc10c8be91ebe3ddc514813908f61c2c29c90e8817f1bb40198091072e038c05f85a71b7102fe2c7868507220ba46e484e109be144c2719217017e154c6f582f10bde29ec6f7416582ca13821cbc0e3072e39846dc825708fe26543218e66872f163c34281e30da237946e48d0710fe22bc6f78303861a11e2071cde90da23992050c5950dd9024604885950dda02463658b6d01c602443428457136e16241cb409181c61b2c0508091060602a40338071072204142bf874a8123038c05080ff0d961a1408280911d89028607186cb0141159e2b389fa81430414722806708ba) (q (ReplayFast.packedGroup 6 0xe263608fc88677192c0168a0f0a6614b41c443138676139c20e8a0f077e14b4325802d142221548c682e10a6609842498b39096612c420284ef02c20c4c28a822f0385145617082af06261bd4117878d00bd13be17689d8880b0b84016864b080a0acc8fa86a10a2a05f455144e7867600b43258a11141e14b41eb846f05da136c4ec847089b7283c296802d0c962c8425dcacd0afa270a238c2e1005a192c20d860b096a12ec20282b323ea333c28a8afb154511be50785330a5a0fec474814c880b0b74189832b0eee1a84151829b040d0cee325802d141e14cc296833b07130f5c2d9818787f2061a19dc64b005a284417082dd141e2b84299852d10aa10741df849309620cec61982c78c5e2f7411682c719a50cee23684b10cfa0834116831319a60adc19d81cb02e61fcc2b690b6843f040c76941ef8576376a0c3c14d0afa061c00181ee830f061c4a341ef830e24020e3c14d0afa136c2e08900834f15f45f941658afa27e4480411397a241b44ff40df91661f4a04ec1d11f3d024e3618fc68113008c04480331db6024c73b827708ee040c08d803d133a467c04190b10ada0b6405a854b16c21dfc03b8df681270e3c0118033005609c4081811b11aa467c18d8069231e0aec08982d9069637dc0ba81ef1f3615b43ff90b1235502260118fa701123e6c1f18473077220fc42f879d20fa20ec85087a7193629843e2844109c613247de8271084a1b04273824f0b461ac2044c0231f4e008c6168d7f175e008c019811b233e0b640e386651ced00ee1ee889c804700ec019819d01be008c04481a71c62005c4ef809300c600cc081811b0636323c33781851b4e2d1c075813704be0272011c08901be024c01981a72066087c805838d003e29dc0b281030046463c08d421f8206046c0348404834f00cc0818388833b1a24092c103023500ee01d819d01be024c019846f163e069c1c98dd3186e3564092821f0a2609b426e84e309fe2c1477b446f85d63c42139c6c10b2900ee0ce808901be024c0198f0f1e32085453b8dd500c611bc77c801b0be6356c1f48cb7043e09443da803b08ce09ca237c215188a31041f1821f108609b454c83b90fae0e74238846f0886151452482590da63c6a230c9a911a906760ce846101be13bc78380df012607b46eb863d0c523bec28c8d5c8b0336c461b8e3a89df024c06f8089204207b42d38e3088c3067427741b38d021182044c1050112160406f80930066041c08d80690be619bc6ae4089811206cc2c0c0330b7d06ce06f80930066375c083811b11aa467c33782b705b2357448a8023186e003c075820d2336015c2c08b61183e051c0d94089806602242dfc1070713046c46a85fd233d022604480df0bde3bea044c089006613bc10a8ef707c6087c13683890da63c4a277c0df00663c42044c08909de02ac019809301be0e342f58dd1186e16fc6ab45eb84ae1bc2277c0890bd613ba332c0690be517ae049802b1396037c2f58ddb0e0e375a2f5c5950d861b140248f268b2b41dc43c907d21922932277c0df01263c2c78384ef0d8a085478488cd04b22a2c6e840898112037c0498ef503da3bec58f8dce8113165433285ef012600cc044838f005607b43368d24811317bc26180df012617ac46a82b7059a37446ab8f07113e160410a80888cdb00448c785c48bdf111414285ef04da2dc2332c0330b7f19bc2e2459581be024c01985951e0607b46e94595963e3c42107c641041d0e5e23984ca841f11cc1cb40df81be1a2410745858c8614cc4d8444f8b6610042df420f8126037c107844f233e0b6446a82b7063601a41a585f30cde09c4279877f1a5e09445b780bd153d113e107803301be024c03485f30b4223548cf82b705b2113c3368a650a9e11cc2698a80889f19bc2c2441f8d862ada107c20f01be107c227866f1b1d113e06f866f020a355220fc20f01be024c019841f0cde01a46d188d5080a277c15f86651a5d107e20f866f01bd107e06f85950d9623541668105089e357c361841f14a11b2e06f809300d2101446a82bf13be01a41ec8d2d0ccb061400b8619968e185e1338783026d16560198585820a35622c0c01100d2061474d454f88e609c440644cb8f5a317c84284d10779113e5618319899a1354852420f8126037c18c820f0022331c5ce440584ae0c6c222844e868b1b0c2728836841f0c6406f809300d2023c1a28a01002223540348b61030a083c07585810b1a2d1c89e809f029a05f4202434580d2023c18d83451ffe1114265434591aa01a404782b7169211141a244cb84ae113e2f782850ada1ef48468174868b095c2f784cb0fe90c6606f919f05b2235415b809300d200cc0088319068a38a45b08185041e03ac48a85810b1a027c106814d080b12d48cd434591aa467c16c82b7122a08341a28b61041e466c2c0858d0a9d0c6606f919f05b228a206fc0df0c621a2c06f85eb0066046c18c81030c623c3c2398619080a210c21f83b907ba2d62202c44f229d0c6606f85eb0066046c04983190c62168431485848633245c24b4285901e1fcc52640df850a037c30b82eb88e60bac30c42858066046c08182850c52356214ac84304da165453440d78426035a142c0330236024c06f8103072630dc2d38dd283cb0b6415a82b1061a0adc0f2907e81bf00cc08d85eb0c2e) (ReplayFast.packedGroup 6 0x10411e83fd052e3b821fecfcb05b60d247e4429789860a6c3e9861d039e42c423b827709222be42a580b70efa16940ac8296847b010411e8f2b078b0a6c331423d883a010411e81991b6a288c2d985330936124a11ec2db069210740cc896d0ca60adc12b89151c8208f46d9436b9e560a6e3608f288103028c040422b8a02174a021c25f0085078630486010a5a0ff2040c1030061010604081e110aa10c402041c382060652020c5c70082020450785330a5a192c0168a1110aa1a04184829b05d208ac0e181b7029a0c4c59a42e985ba0b841cc8a2d026d0a6e04080410d020c24325824710aa1a2420e811b005a284416c8a0f0a26078414d836b0bc2043c2028ee11e4e358431e847704ea0fac0638017078a0ba41d9440583a23b7c6af847704ea18f41f5821d018e005c1e282e91112224c32f86fb0d610f1630e87d3179e1d4a1b5c041024b1a2420e81248537020402086810612192c42a8689083a046c0168a1105b2283c28981e10a3a040c2f08f230d820572130ca1105b213dc0e88ee10c7a376a020c5c705360204016864b14220b64507851310aa1074020819502060982176c2a3040d0a6e04081e1083a171c0e24261823a3caa0e2ca0f005a192c5088533038a11bc5438493167209842588404838b00b43258a0f14220b84299852d038a2a1c26d82ec838b124c59c826109620a6a08ec1d11e51043e77f81d11df9020620e811d010214dc2fd823505be13746838c7f0c8e0e3c34080ab021e18ac0ca89ed13be13d48798747026e2c3c35e87e9087e1114350825f018d020608e8c230102047420e868109460f140e28103112e3b920e2c36b038a18fc79f4081823a0e3c611841d0d02128c1e280810c3e025c0ca810302ba3922040c68109461074315810f010206540aecff304ea057483f44bb85662eac15a44a38b26447418d8bf9233d02060408dbb0b2a39ba1e2c3cd09461b041d3c1031ddd04760f0841d023a191c12485371a0e04c62c3812989ba47a42b584f50e8a2df4395411d83c21074098811d0a063f6428781290c762ddc27e852d078a12ec22f83a6823b04c408e856d224a3f6208ed0c5087e04747ec446384ea2b72098c1e10262140c218c5010ad614b428a413182620f4604d8f4c879b3d2c0818ef082630f3443c90a1026215b426f84e109c60f442a2839e826313e41e690770f3a46ac09883d10a7504c662f8879214213742718131065e009c23b8d3e879b13e443c90a108c615b426f84e109c610c41cf83cd0a8b111429dce0d0a330e3c15d446388c6317a28ac635244e0b3486f446388ee3a3a218c32f073a0f741eb80271b190f4e26e846307a504c60988c5e849310c4124450f8a0628f47ec45039ff21b047fd44f983c23fda1cdc5710d020c221a3c44510f242840eb83470735088612b8220841700b4325820b040e0b64106821089ef3b7c4598dd889df180424941e183c2193c55e8040837b08a40de44e789e213da0afc06302bd06ce00d81b285f718d4287422d85f608b224dc3f9156511a65448bb4889b115438a433f88aa0cfa14ec29d124905fe2eb817e862717fc189441b957e3de21e1cb5117710efe3418b9a8733452c55041a18bba06821a0c45514390cee32487ec864f1be423442c78c960e6208cc681023109f626c853a84d318d419341a7889a1882011c1c10045022e257808a80c318dc030407b8d0201ea0c3c1a712b605962968584827b04f40008785163504f61fa86310a062e32037c64304f901060208ff7083a0104037813d0137040c779406f8c860104037816512b6288c1e184e10b0e10742498b39096209a4317809b0cea19e439e8187047109a6270857d162a22843bb862d0d4247c433c4165808201bc1df85370a6610743218493167212c40b2862f0cea19e439e818704d20ad41588317159109a61958160830f0dc415182e70d421b94158416580de10742998493077e14dc559406f814614cc29685b30c8601bc31781a7029a1ae41fc867502922762051c64309ba13841e985610b0e15f434b406f8b6614b4299853700de41a4003816515660532037c5330a5a061a02fc1031dc50106163841d0082192c0168a1105c2283c299852d10aa0cec543849304c22ce425984b10b3e137c03786c709de1e3402f822b045e2b2415983370a3a158a037c64b005a284417082dd083609a404786a100de1ddc1a080a28837192c0168a1105c20a6e20d887505060a6c686441b95462cb41bc82a31a190cee507852d0c9600b45088855058e01048c6853306761b1c27783fb029a0c4c27c851d0ddd0cee19d864b005a284417082dd141e14cc296841b07f60534247c26913ca0c4c350441b8c9600b450882e1141e14b442a841d16f60bb219dc54d089109a6339826704d20a6c3d243138b72126c26f42ed8836182c1898aa3165a0a8c1bc82ec8627106c305887505060a6c176c777199d0106325802d14220b8416e8a0f0a66215420e8041077e124c1308b390962167c26f8ab30c5e42a433c86e3045a19cc350404190aa192c0168a11141e14cc29683d70b660fe4176814d13ca284417082dd09f62e140c785b90b7608b408f8207091e010435042c786263f1419d864b005a284417082dd141e14cc2968855083a0efc24984b109ce0b8416e82c689cf04ac33e8b150459))))) (q (q (q (ReplayFast.packedGroup 6 0x1042d9846d089e0d4c51d81d9051e1b040c3825706923c5c13884450fc50d260208643020625fc02a418786a6190c6ee81871c810a3e2f48a7b1bb9076678086691c35061e081818682c7021c0ec80f102c60d2436083ff1db23b8c1478ede87ff01041fdc10312fe06521a4c04114760a840788a7b0627241476c42a194f6372a0b1c0f1008228ec01182a10d820c4c12b816303921114271887d09be0adc2b682b3061a1f52189c4311c810a8607887d3179e29ec1508a95120a3c42150c85b1bad03c6078804083b3021c0208a3b03b23e8c131cf01202a386c16d8a3283b3021c07181b9804605be34481c31da9058e81e8a271e2d021e0208a3b010e190c1a98a230b660a842278483062618b40618e0d1fb23fac7ca84450392095c2ec84e310fa422428140c3808228ec06140878082021c078c06b0d060d22043c3f9010e3e2c7f580411476380c12b85950d823f9c75281b8810f01041c7832907f20104001806901e2021c0b18f9503921764271850309ba18d40ec4163888a18f47c78041147610c40b78f91056e1b044df89ba810f3e1c7ec82570b2a1a0436080871faa34f40b140f180820fe451d8df31bfe03c470641b98d021db4423808681e3010451d8e0700d2000c015843102de382415b86c1137621e427190c9214206e40e5826301e21b521fcc0410056192c5078a11240a2f9c150853305ba0b84305848e832301ac194416f93be04240c8812302de47720c3c18700a90d26020802b090e17e41a443c58ed2033a1a9c041005607843218487128641a42998b268543010401582a08693201c21c8583043612e405c852d07aa0ffc53885b680df18b403743039dc60fb46ee4187808200ac0c342a18542256a16fc68319d90a86299852d00822fd41b3426387ba0fec1ce84e3037101062e38040846b1a7c34d82630519069e183913681031a2404041398d823c4a05fc02d0c9608d42f84081820600e2020c081017e0102094c5f723e502fe0d384530f361382040c0410542010405f808105be2d0432385371a0e04e409442df85be020402080bf1d2a0c0c73685911512137c21f84e304e239641cf885d15f90c0e05f80810e6d0b7e02080bf01023a3c1e987f8838b040c73640bf8082071405f82df0692164454484df1a0e10fc27183f91f410b7e05f80410066071416f83490b2201b40bb83031dc50d260e28041017e0bfe019805e85bf06ac1a982ff035902fe02081c505be02fc7ca42df8082071405f83d300bd092677081031e75017e02f8f3c817f028405f81df9da6040c79641c5808207140e3c6830c5a077a09cc1390c8614dc68384dd0af2121456891710491071602081c705be07141a483cf078a257401381991ab90d261a485911512137c21f84e307f30e7c29c883886930f3c0818f7d033225740138d70838b0b7c0e2808100820a841e686470a6e341c094c58302510b7e37c8041010207140e382df07f210c41a443f9838a020477942df85be2c043ff826d02060fe42c88a89155a137a1fcc3cf1efd0b7e1e882a18b222a2403684e10a5a116211ec59100da22620e3c1c501023f641e79014838b0204020802d0e4e07140e3823982063caa0e3c3d31f090716016864b14220b6450785130e4e071408ecf25086204720e2c103005a192c50882d9141e144c1e987271efe07442188f828103038c020c041047a1a247dc823d0d120104754823d0d1207140e3804120863fac4b0895d1a0e09dc0138da522260adc15882b305be02020e3c1c5047a1a240208f1700823fac37c8239038e41020e2ca0f0a6600b43258a1105c20b742968727047a0e3c150802d0e4e1a240e242a1962a0aec474822d026e030c0a68aa305420c941fc89d913ed10a63609040880b040c76c423d832a1014020823d02063c5a11ec041020608f2202c0410762283c2028103117d1016020840502062af478b44058c96283c289802d14220b640818f1103a23c5c6118f1287fb10ac10543d389162a242c88a0f0612137c29984290fa22a1a16bc6830c5509261fc80b8817f163c342802d0612228c5918a0d0a6602fa11eced900463ba20e2c431038908e661182d682df0514088816e846b32e42778b80838f1b0453d40418b8e01020b1c76d108d04c608186ac81470ff475e408182ce214a020c0410102008c09880a31c8d04c60408689083a01040b180f2814710740ce8081883a08f432385371a0e04c4040823d0cd63a5411e8d07014602040e38e58810308f468385370c8e1074040813182620922040c23d1a0e0204051c5371761020611e866b0082020478086470a6e341c2b6841d014608d409d82d90f2a0f4a051c0a308da2672040c23d12ba009c29b84dd0cd6107427a91e9226e341c2b6804103c6071c1408b25047211b40404239884a212c87d80b7026a049c4c241c7847a14dc26e841d0c8e13d48f48d070b6a138c2b6895d004e001c02081e30fd20d6421f810300aa028c2c381c7162a12bc45084b10eee15c433c823905461a8211ec23d1d7a08f472c823d0082078c20e8a7b05ae0ff63608eba878b3b841e78f22847b08f402081e3083a0b5e17d8161244e276418b82d6852f040c770423d878a010411e82971f950f1602083c50a923f221e2c041047a0d261a482db07890d261a483cf20a10a5e1e79052847b) (q (ReplayFast.packedGroup 6 0x5060828ed8821b04147704059835e2472024c16500b205047d28049020e00e2024cfb300923e641f182711f72467c16c8ed90a422a3a024cfb3021a35f4024816b0cca39d20b5c47b031a3b62024c6c31f6a01247dc410d87d226043ff8843021a3b620a0c05902d6293c0b5805916b605ac0b2839100b2063c0ef81910281077e1c181c8830301840c041c98b5e018426b418f806607241388033031e01ac0ef8d82831f00cc0c74217820e3cf20b5c16500b205ac0198fc482d705ac0198fae82d705ac5ef806d07220ca401981c98392086c4ac913f042e354210dcd7907d226043ff8843021a3b520e4c2711f46360c6328981098e19ec3ff416b97be05060198e7f0d4e14e4290884502823b5202cc165039201640b581b98d123ee20b5c1c902ca058c02ccfa71f623eec02c8e7702d606e47cd416b9cee11ec13b8c011afe01b40c0405980da3eec10d8f9b07c601640b58d7e80b301b402c421b80da0e0c6bf827103bf473c60041c98392077a0f0cc2305f5077e202803883b3115c00d84ff075225ea0e4c2ff02c906e60a088430079063e73f818f1b0506de341806b07e625cc21c41a780663b8a0c7c47b04ee30020b5c9810ffe1a0c45341659f16077c0508f9482c701b42c889ee8277005c721413992ae0aec69b4121820e07da08fc9fd1b8201a41a5411d95f211dc13a917f0fb9045601b838f1d5a247c7584113806e3c7c8be8f1a813703744a987bf016901be037809a821f111456140b9888a192c05c4101888a095c40240fb820a3ba2078c61f01bd02ee00a83f7004e00dc64c83d70bca262430880ba81c7111430e81d704da11b45b58b7281a3095c58840cd8c96044a037ca231a1e1c64037409d8fa623343d1820d0139030e034803707b603440d191cc8177157c30480fa811302240118fba81732f444af820d101e02765ec8aa2813700dc5a640419dca008c76a4037808200ac4ae8036810f3b6430d8ee8806f225c04380410056190c4ad816503c2042401b809d020100de04380410056190c4ad8165170a15b41a988e90b8e01540f68037071e16cc20080c30652004423680bb0242183c15b820d013602e47db84f31c5902e621288492192072c14b409b9c163e4c7f48bd11fad021e2e380f1006e026c0669043006e026c0668fcb006e021c04d804103da02e406680e31c86095c22281c910fa138c15b84dd09be0ac41f382b281c700dc04d80cd0229026e05c8087006e0104071816303da026a071c087006e01040f6809b01c6043c08ac2390329043e0718a0f0a5a0104015864b142202e4218813881c70104015864b022a284205cc041071e064405c40cd80461a2414b811a817300dc043804114760fe404d897f032a08e4020897f006e008c124409b9f26382c31e80f11fd1021e01b8eff02063d643449018806f171c0668037008200ac321895b02ca026c0438041005602e44ad40cd808200ac06680368173078c08040378136078c04380370bfe1824305810911d22e1407180b9020204ea01bc087008207b4218809b00560e3c01b84e109ba068427a8385029a0f5425a89bd021e167408e81b8821f01a487289a102d60aca01bc0410056144c29685331816053401b806b08d212d425c836708b6086a01bc087008207b4218809b021e047408f803707121f4c53d910113023b7201bc55713ae10a47208271006d047e08e8d831ac60b6c0ec8da504ae17648b986c120a104760118689032a047436082a102060c4a087c1e30942043c0118262821f3e7476a87fd1f3d038e3058041005607b447484fb170a16dc2dd80030f75026e071809b010e2af4020802b0c86256c0b281018c16010401581ed11d213ec5c285bb0f76000c0878c25056a1b6413f831d019e0dc4080410f864a17d408f82bf05ce0dc41ab8101019d038e043809b008200ac321895b02ca078404eca11034e0b840c7809c819b190c4ad810902c90276321802b14220b74116813704f22a8a04dc09b013a3e5404e809b010e0104015864b141e2844296843102720104015864b14220b64507851302c6065408e81d11f89027604d80e30d12065410f80e30d12065404d80410056192c50780cd1422144c16c809d023a1b04087411d82063b7a087c0410d1206dc0318a0f0a26033432580e30056284416c8689032a1f4c4f9810315ae098476e409d813a3e7204dc0f1010e043c19e811d0862026c02080690a0600ac1c787d310f22f3c12c83d306920eaa1e9c2570bb2297c7f243ab9c1208ec7034349808201a4015838f14d509666c3890514d634a204dc09b03290476020802b0c96283c508851305b2096408e433d821e3f647808259808200ac3258a11141e14b404384310206065409cc47111d20d9a087c0870d12043c0ce81391dda354c1f5821d04b21a047778635075504e6020802b0c96283c06681b71422144c03182d9051e18f409c8594851f375c0e88dd883b334cc0e88d30836f0104015864b14220b745078533229606a42968187073204dc157833d0eba15ec0db89a106cd061e0158279053a2a8a087c0410056067477d8ee50c96283c0668a110a260b6408740cd808200ac3258a11019a283a0b1c0410056199c243864b141e0f4c5f2860b15cd033638780cd0819021e020808702c60d4c511844f030e0ffc77141879446) (ReplayFast.packedGroup 6 0xcf209cc06907220ca417680290e4e04ec0b0830d020a434c1108ddc81f340146cb9019085e405206fc02900d20e4419482ed0e4e0e1c09c827906560d7c07c80df11dd03e606f81051a4a376c07c8dd8827704146b18f2b01f23ca209cc387051600a4034839106520bb4393814b040e083401480a902720c7c06f8e268273090409d813907130f943c5424199961fbc84281051ac60904795432b82c20cac9134387805201a41a589da85db01a401482bb002e06143138b4714222c5416e813704f20bb43c1438580762d3a1c1c03b1f4d08be0d1859680af08bc02b436f9ab22d7c7884045808a012a1b3c1051e190d5e8ea80d486a7253478c41af872206ba0c6c63703190cfe0818f648307060c3d6433d9e0e434c6e88d57043a2332195c2dd06550c7e3629030830f0c9c827413d8c8a1292061c70d0f5a0e8c6d3408d805a192c1fa896715ea2c6c4c485e5027a45e2025c02d0e4e192c8ca8943090e01ac5438a110ab617d429e81870d3217741c38436808b00b43938069071e463c3258943090e2a1c061855b009614f42c581a3008a02340b84307804a0f1a02bc057060e04da163c02d0c9611241558be6847f0e9411f82c701310c4e02c816485d7040c0fb429789a6135440b426390861e620d5c4e309ca13247da419d81123ec20b2c91d0e260cfc2098494814f001c393405f87ca23fa01dc1650762017c20e8473014e0a1c0ce8689032a06ac175829704ea00ec14089311da500ee01d816500be029c0ce8473083a1a240ca82eb04c6040c2398af305423b7214bc41d0d1233040ca42639daa3e1c7388275076a111c18687c1056a20fc1728ba31f410676053805f02ca00ec13184731cfe09d47d1829712c60b9415a830d156a0eb409a819c852f3e8c13a8473083a3b8c7e58ba30a5220fc55287c120fa1e7422284471bfa0a5c0ca42ff82b2055c3f042a18c8a184a131cf9505422dd40dc40a780be059401d826305fe0e4c61b841d0d120654053841d0d12065423981031382372c2718b5c85ff10741fd8ee284c7098c20e8689032a040c0ce8ed484c73e8c29a8d82833b14d46a8405f82ca017c76c819d1f71017e0b2826302c6017c342858f1646144c17f8cd680bf05940b1805e85ff2ad41868bf9056906461c9819084c705940b189cf00bd083e014872683e30e7c1de843f08da10da0e4c59109be13842ac85410bca28220d3c51317a905960b2803b034e327c64d8f9b1db6072423981f11f1a09c40818f351f82467c18d82d902c241742a7889d1f7a1ffc88085250a2e0f7c27490b110d61094432857683e3258c7df8529173e239c421843f088a37dc3db8fc11f7a148c12f840c83933b6c7d881c9004a040c1318f34834f059401d8b03034e07c44b181051da611e475f820f0d863b7c5338ee2841f3b4c13884730e1a3b7451b820e83e304140f88ee0834f04140d342a185423e520d3c2ff1db2069c76942ff820a3b641c881071d7e0bee036809485e3041c12942db8d8a3f2a131c011131906be341881082cb00ec0b2841d035e098c13bc15303ed098e13182fb1afd098e23983e50f321bf441d883f087e1114850907d0f3a10942b6826304ee37da131c56d020a0d8c1318ee284ef181484f88c084c723545b0912082cb05945db810716d906be5818f9a82cb059405081af1f81093e32083910d0645020d7c0a1031d03968cf8b61063e465a01dc03b035e039433b8405032906e62398425109641843c88ac520b9039601d8677035e06e401dc263035e00ec072824f175e07da127c4730cca39dc13a833d1f1a3b6c16d899d0a7200f4353884510a2225404185170772108435880b5016e12a42d285ce81cb093c09084730cca0da418980e51c8e1a9c268899c81cb148455b86a701c9047683e879d0239093e012847303e21c9c1b482fe8077098c23981af04ee35fc1788f8d04e230b47dd86311db60b6c7df86410812202c425824f08420c3421f82b516b20b6401d42db8a520b6c2a742f188e63b6c1b48fbd067a07dc1788fbf05ca1c9c15a8029061a0ed473b43498c8a24ba19ec47306d23ef419e89ad1f810cf676d8fbf05e30bc45cf427784c606bc13b812108e60bec1b481f105fe0c4c616833d0a422adc2a78a5b03b10cf61c68edd0c8224bc77143139da6107c7c842ff9dc2107c7e342fb820a3542150c6a71cfd0a5e032811c84ef098c0d7812108e60da40f8810d135a076455b8ee284c706bc7d881af0281098603385ae842f01ac1f990c283bf13fc33f41af8762007c0d78bdf042e0a2c17281df12ce0ad461289e30d0a0c3490f91d30a262ad45dd4259820a3b7a0ecc6c31f9106be00f81af0c621a2c5ef82d1042e0a2c32290971f820d7c0ec822d09ad092603085ae842f2f7c0d786310d16072410b803313a508b659e823883b316bc14981d883933e340198fc0835f10741d88049035e2f7c0ef8bdf05a2007c14581c9045908e623d9154845b3efc79a8e771f7a42d423d82750f82103a10dc47b1989077e17286490e4e0dbc15882b5000e00a43428b8911921d543c0843d195a12520ecc0611cf906be0d78a0b09fe007c89284dd166e22ec2c19201174e44dc4b1854080b311545368b3700b106be03381d8831f0414771418d88aa08fc389859b0c12182c5cc882082d72d3c7d341659f62))) (q (ReplayFast.packedGroup 6 0x91c31b8649204a1b0458890b503ae094442f843f0ba21aba1b2c105048e19241c4836503ee467c2ca820113fa37421b2c9131e050d76325824682771b0c3628f268117022c1c883488117022c8be876d02d203465a48ffe8117022c05088ed06a6022e123808b16f2192409d9023204a387c36080d08277091c324808b071204ea1a9c0a11255090605081070dd105a60b4841304810d2e83b811d8f82047217dc39105f50d16036879e86830c7c26542f780da059211cc2391e290b5647589c705e60c3453c8e12853f2cf4131415784ea11ec55a83bd02ae44c20efc45503bd09ce1f28845107218343cc426388f61e6211fc23f043a3a8c75a8b9f1ca508fe6a28d39173e352a11dc56d120108668178c212009084628087ba83e7019c4bb40f992ce3aaa058c38f0d0618dc22a809902d21bac240408f80da023a045c681005a192c05880f90c6e08fc22a80990006172c5ff808a835718d4340847704ea07cc1288803100a202c21f8815053e44ca00dc01b00ca06142b341a7952e1db412041a1806e0d740bb81a1239a14f4308884c81f31a1410c408b8116287a025c645009503c623b8e9681d70b5451c40df89c2069c26f404b87262cea022c029008a012c325860722fa1a0406f83b707b20bdc123830905b20ba413c8aa3041a03ac07880f90356084405c85708423012c1c7820b805241d20d5d00f0422402a07ccfbf04223eea078c04b008a192c303917d01be1a041db83d905ee0b6418482e904f22a8c10680eb048e0e3c0148fbd201a02e483a857081d740dc81a82112065037e0228681009645f43258607076e0f6417b824706120ba413c80df01e203e40d58029017203aa0d5c34504b103e6022804b0c96181c8be8681076e0f6412382f706120ba413c80df01e2111407540f19546083432580f101f21b0c08387d300aa2f3c23040f9820a3bf2078cf9d1f3e082c7d040df80960114340864b05ee0edc174827915460834123920507b245f430380df061203e4361802901e103e61848029207e1b14078c0f101d707b42b840df9f6e3ecc7cc8d7d1f6a06ac5f740c38d4a372a02bcf190baa3c6a025c04b07060114340802922961c9c1a0838700ae408481290230d82165443c8e1f10de1e2425d8fff061a0c6c11d907f103e366a02bc0450d020e1c1a080290e4e037c025838304e6015c061810301f207da061c2630a52030c075872f0d820d946d1893b1b1d03ae6d489b302060adc46a81f6818740cc805904508e61b04061405784e6011434083870052452c06f804b07060d2c77c8f0f1e3225242228dd513be005c07c8063186e03ac1b9862700ad0d2e0228681070e0d04014872706a6098e8079037208e412c6d583e308e6098c4a5427381be09cc014834b00d20baa139c78900960e0c022834107323c6c1398dd4873300a41cbc7271e390d4e02283410d020e1c147cf0f1e361b041a940df8096037c1cb804481bf01141c8806b0142012c1c180290e4e0e644ef907506522b7c022868106820a4c03583910692037c147861f2296028401486c123c20b4415b82b3056207fc2f685a923da1a743a790c308da2da2147c0290e4e0a3a1ccc045068200a4393804b07220e0c78e8f1b0d82165483a8dd4872f028424b8f5e870b299c1754373805209e4364404b80521c9c0258385008a0d041b983898d8a1b0c8164373808a0d043408373020a0e1c01487271e163c247838871110a12ec18d812086e70414340838700521c9c7858f091e0e21e42ca82931ba23bd41e3823b1aad0a3e508837305d1085e1cc82e9184a2fb2025c385008a085c2e280290e4e1a041c38341051e0bb407c804b0d860c7c81f404b8c3a1654421804b1c762aec69a428f8d8a16542e2851f06821a041c3919f05b20bb4082828e842f01143408387042e0e8c05080290e4e0e241cb43a38d020e1c362839780d60414050839100521654149839714d6373c6148dd6872f041c76643898d86041c7c0438780521c9c322813d05d228421b9c06b014209e4014829d040d0d060148727081a04f41e540938d8a024a19ec68109921db4584837284c7098c1d9432b872e0c7e26984d52155037e822900d1c6636a412b80de842f1324283850d036e162410b42d1839a095c7188b5f1a5d09061a086bf02d1037e37f8a5e813b1b1480c404b8a3e14846ed40458052037c02281ed00960904393831f209e38dc80882d1064e0272120c0df1f81012e0258045808a037c12088ad03ed090606f8045070600a41c89075048200a4393832b0206434a195c5950cb9090639390db0b2a37a206fc0450242037c025c0450095037e06f80450241037e06f804500521c9c1458011020e35dc7b383891f09037e02280df024104e60828f1481bf0114145801f1409011601482ed01be011412081391f820c7e71b80b9207104e609c824180520bb406f8045070e063c08282219e2e02e46ee40df81be0884120902700521c9c17680f900523c7c6d68e37209e0f9412b85290776092c42290490c8a22ca120c0df0705088606f8139805201a41a5901081bf00a439382ed070a037c1c38139063e04ee08285951ba104e617680290e4e041478b90d3181e377207cc06900520ca4313920514222c542cc40df870a0bb4014872700d20d2c1c8832901be191407c8139020a) (q (ReplayFast.packedGroup 6 0x22c08580851e3d042e7828685005a0c2408986c10b2a07a42b8408d8606356a045c08500ae022c046811f02ca11ec13a81d30216061c17d81611b560c3413188e10fb905960e98103083625a47bb411f814211ec13a81031eee042e17281b2811b023437680ad8a52074c55a816d064d023629481d302062ad4360830d02c23dd2045c085011a02b4045902505ca20b44b182b5056e366c18687dd101243241278b5f2041022e01683910e4e040c7bb808b030e165407fc2bb1c6902b68138391005a02b43608b1104ae040c71b82bb1ef102b6045904c811b02140508685015a2b7c1db808c81fb192c3249024815b021405686c1014216540818de91ebe00b40f440ad814202b4325808c815b02840568391123d02b60818f74810b021402b80ad0f9603f4068c2e5056a0c3406840fd88f60344082810714de434c13a847b0c3a26640c180830a3602d405b88dd06860632056c085014202b417282b5061a2854068cab509a623aa056c08505ae02840828107070e3b3a042c0850e4e00b41b38727005a0902042c08516960b5c1838105005a192c3e988b303d236da042c08506ce0414056810704ea00b41c88ecf00da0bec15d8d611bb6095c06e880310161a0c87d8651071502b602b8085020a022c362802d0c961f4c30e88b304da2164794836307ba075428983c922a23772045c68322f502160508105116a1a1405086c5020e3b1418488eb10f20c344378a170976306202bc08b00ae02b4749808501a20b941418ef881a340448078ef9200e040c0fb831b11aa058415b873505a902b602b80d1015a015c49589ad13b502b60458057010a041477b82f51dfd021602b808520220284476408580ae034404282e500ae0d4c4b482b503fa0c34475408580ae022c1a9809d020a08b477f407ba06e1b0481a405d9c6a1b047194057811601ec056896300ae3abc042805d00ae3a840128e5108e601444218103050a047a02eceaf1d622de46e081a71196165202bc9630c6e00540c0805701fa3c3c86988c280af06040428a97004a0e3402e80ff03ee467c18d88d50caa0b6419e82b71e3a3c646ea80571e36271c38281d081ff005431b8f0f0356059202ec2470d02060454b8637002a00941c6810303ee467c18d88d50caa481c0fc833d0ede1c0c0a6858d0ec60d840b9810b022e01742d583dd087e0dd481b90350d8203fa0b2c1031e3a3c3c78d86c1118503e623a831b0a5201445b388430d820a145b78e32815b01ec04580f9015a3ac4056816505ca0a0c78f41b3856a0c3411c4165815a3c7c07ec637209e11ec81c8165003e03fa056c38d0c6e0d2405680fd1a8e3a847558eaf08e6252c49686c10c6606cc75640fd8c6e0e34056834901fa3c7414781ab1e1d03f613a847b048e18dc1c680ad06920ec414381030a7e07dc8cf88d5040207fc15b89fd15a60b4429487f31b5603f48234249935a0baa0acc7e102b20eb207cc07b011609247288b79071a18dc3418bc71d5e18cc6a38529049603e2124c24901150cc61728283856a0c3423d827504732ad409a83ac83a709d423d87d303a6266207fc0ff118640da0b2c369064d03fe30e8843174501ee0b2808b12c608e419887cb152e021400a82830d8a03fc75381b300f60cf42398dc5087e0c3452a428385063a9c55b8e5685072a5c042851f020a04848cf831b05b20cf42f0423992c60cc400a863704721b0c3628283177a40fa11cc8c30c3a210c082823886831e2c57b433192c60054012898d020a260c1ee81070f163b3a183c6c51d790b5e0508a1482cb022c0b282d70f9626b450a42d785ae0b9417b8105060e0c7c78b430784ea1b5a17bc9ad02410b5e32482d6847f11ec1dc41658116059411f82f706563a9a17bc139050711d41a0423f870e0d9436283310fa618740908bcf1086235415b823f0395082613a8877016a02dc35888dd0bb60d340c6c4eb033d0596045820914ae0e341d8818d0c8a18c484b8164831b2de4141818d177a0d7a0c6c16917b61f4c0e78683076209d423d88eb00c202dc186919303190a0e08280a1116908261c6808b0762082414186450c62425c083868316760bdc7364283811604141834209870e022a0b2c68308aa2cec0b28003000e172c1d7844d0a9a1aec104820705c20a0a16bc38d0c6e0b5a1c3c6c504590d9636286310c3a42c43c583dd020a2d6421f914f1c9d0d760828d3886633adc2178d4c860f1e2c69c83e91ca50c0e84b83070ae1022e0458303187d047e08f8e648607022c18187cb1d6102ee016864b01760fdc64c8b3f06610c0e1ae821d9d2603460828e4a811b040c7af408b811a022c058c367204d0236016872701620344045808d2022022c05880d1011a276a018c1070061034601687270162022c06889db202103460688f1f01a200b48248275020607dc31b8ba513fa36b471b821d00a5034606886c5005a41dc83e8105020e07dc4fe8275060503460828f2a8163071c04580b12022022c4ed80b1858e192c058408b81160d941ec80d08707019408e43658c8a091a045c08b06ca0344325838320163be40818055135a0c6c340917d201e403439a804d09750e0e0828efb0d0245f41db8efd02763bfc1b9c87107fa221418684ba86cb0d741b283730356406a1b9c10503563c0a1b2c35d06ca408c80d827508ee) (ReplayFast.packedGroup 6 0x25623d81570a26137427187c507ca0e4c04a405980b23c02078d14b0b1e1a1436d8b2281d3130c20b90a50536110c6288c551491038691d908503c20dac3d64095812a358a056c05d00ae02b4068c2e5011a0ad42898692815b017405680d101c2015c28984e10ada017434480e881c3052c07040e98a52410c09a846281c311ec13a923b10ee2ad441f830d0f8241f415980b7016a200c15b819b04aa095c18884ab0532207440d844b234603a44d986b681a30bac056c05d00ae00dc05c80ad0a2614a459181031f0902b60568ab50206074c1868f8502c20b0205cc06d0b2213845ab85130bc61a4c0bb40ada296163c34286b4811b0b9461882b4811720b419d8591010901ee16e91e680b300dc02c8683062618dc22a80030b56120420984e680bb015c02e808b01710176046807b00ba107402b8103032a00dc056882d0e4e0b944b1833b00020ad4042814302ce474c13e87ba815b11dc01b839303c60404712879700ca367c08e8833002e06143dd821109c613d41978ad5073a04ac7ef902b087e0f7431686050cea1a1c315408d8116015c05c805d0116015c03d841d0206065401b81011c4e1e5c0328017030a047410890770d8240ba045c05700ba1074344819501160b9415a830d05fe02b2045c41d0d12034203dc057011601ec01b9005011a40c203dc08b00ba015c03d8037200901ee01b912500f60862045c057006e017409280e1011619241238ef481c3017402b841d0d121be4068d14b0ebe0654053c2ff014d02b623b8ac0814f11dc13a8463075a15b4186873280f71b04413405d80ae017403d80b8811700dc785407b80ba015c01b901f00f6017402b81630115021604284de811700dc19f882d0a86192417281fb056a0c1418e837106a2065c1278a5c80f7017402b8037203e1be401b81c900f5017602e8057015a03840458381014e0342070c0ad006e1be478180d1806e163c50688c50d0a2c8c2718b571ba22aac066c257087e222a056c68905d60e04053914b0ebe1a2401b858f141a1a145918b5709c62aac21f8a2b073e040c13685750c390176056805d00ae02e601b8f0c815b017402b80371e0600dc48c8ef4811b20b432482e503f613fc4f1868b0dce1372042c82d0f8e045c480405d80ae017401b8085112e3ff2042c163006e01ee0818f6680bb1a240e180371232311a02bc08d00ba394402e808d1d62017404680571d2e0214750807b04923aba03dc52916261b040818ead14ce399202bc08d010a017475080570c9600b405c8dc122fa1a0408a83b7061214c4757405d80ba02b4066405d815a01ec02e808d010a3c3c23a8f1d05ca26b40fb8275056a0c340ac40ad811a0174056807b0662413a056c07b00ba02340428057015a11d408181f7135a467c8a582dd020238d4032811d0d02099c41f82e90f3236ac05fc0f5153d02b6124903680f7023403d8f1f00f6023404280571e1e02b408081f71baa01940d5834b0d823c6a056c15d0d8206ac78d407b80ba02b4046805d010a2e8c41f87c11076432408181f707621be429f8529050e235418d82b7039a01ec23a8b31048a02dc0c9816101f101ee4cc816100f50176046808500ba03f406880bf204a3c1480d82e501e20a1c4b181fb056a05241868275075a049c099898a817f00b4393808d00ba3c74016805d011a021402b8727017e00b41c78103017203fc0fb40d1811a017404280d1204a092478240d180ba023408f8057011a0174042802d017e02e408181f7135a38d40168518817f00b4393903680bb017405f80cd811a3c7a05fc05d011a409c016838f017e0174046808500ae02e408181f7057638da05fc05d011a021481c405d811a017478286f907b21a040898f190d820dca02ec057010a023405f805d020604047af8e1f00ca047483b86c10356408a02ec6f9011a021402b864b005a284405c82d9019a040c0fb831b02c200b41c782bb00b9033602b8085020607dc46a82b708ee09d43e98b1103ae41dc0e78bcf04aa110442f80b7039633140d88135033603844f940bfa03600b41c786f9070a01ec2ca81031c520aec0fb408d811a0cac05f408d811a02144dc40bf811a0414726802d00ae021404681051c9e02e41c7810703ee0aec6db408d817e0cac05f80d1011a021409c40bf819a041405f8727005a3c3205fc08d020a3c2c02b8085011a02fc082838f005a02e408381ef03ed033604282f700ae021404680bf020a3c2c082917d0d0204ec79383091fe6244c43884e50ada07dc44286e0817f023404281050117022c781408d870e02140468105020e07dc1b3808500ae02fc362802d04420e0c83b40bf810a3c5a046c6c5010a015c08281210636023478180911fe629e46e8408d810a1b1402b838f005a023406680bf0caa0e6a05fc0850d8a023437c83d900ae021401680cd0c96235415b831b072a02fc16387d30c3a2f3c4af81cb087e083455181a100ca15c4340882e811b00b41c788d5056e1f4c4e38bcf1ba619541a4836e811700b43938f14810b02140458e511d620284571408b810a015c045810b011a3c7c3428f1d05ca1c9c4b182b5000e356c186856f04e5023678f86f908f602343228f190e1a1b041e58f1a811b0e4404686c1123e3c6a046c595053e0232085c08b010a042c7828085023f00b41cb410b810a)))) (q (q (ReplayFast.packedGroup 6 0x2a44282846708fa007c1c68c3700c6272c01887930c0612f404f8185022e0acc13f815e80c32ef400f804301ca198c50a4031a15a30dc20c401b803611545de824f0136007c4c183dd0b9a0234149834504c21e7c024803101e201841a040318b9a042c6d0401b81ba2ef40248637003600c404d8641010e40e413884091c6e202c1f640878d860c7c82040318036012406e803120ee1e7407885cd087e17a48a78e288063041407c85cd087e41dc3ce85e9229e374a00dc049177a24f4018809b23d2006c07286291b59006e233893d0c6e006c0748605062e099a018c049006224f44eb8dac8063041449e863703c61f4c83b87a30f3a00c400d80bd010d037606e80f3122e409a079c049204e168407940f1a27e084c07f40dd977a012407880dd122e40bc36189170bd2389a06ec04901e20372085c213119a43741378dbe81bb2ef406e80f98fa6440407c85e91a6d03e61098a3e81e32ef423e893d07ea042c07c80f113ae3662085c01f008600c207fc5e91a5d03f62f48d2481f31b0c81740f39d6206646d640f18c3a42c43e987a30c6200c405ec9cb00c60614074830d049a09443028a9f087e02f4494842281d3007c4608b6f134608ba072c107157d037636181051e51034601382bb0241021600f8084819b117c20185ca809301040f180dd01a21074066804881a3034400f8041071a00ac8c7827681c7010400f838d01c300ac8c782f081bb01042d080d1807605aa066c01f2329010e1c680428187089c0de40bb8852410a05cc03716ad02d63409132815b00cc07940a7806e484204dc35f030d024e00b8c0280af01147c6404b8382012a000c1c100010116022802c808f245c50c40418082015c5a98041808e00ec0208fa7005a3e3404980331f6202661ec80888127011c0208fc081232b3c7dd4041805a0104575408f8c6e0262020c96f0081022e17e885280870aec23e8467030a019404f80430c09010601d808f006601047d2826f08ee267429c856d0ae61a0444a8f310d620c6c5974041811e00cc0a0808f012600b404d808b020a372c04880408137023c019809b023615cc33186c31cf62b6a045c6c301163e7c6fd885109aa46aa049c0a70126198a053c0ab011d026e032818501c90266232850b1349023e0ec8662811b02641d28455089a265c1e1816906f246ca045c5391f2102162628407029901be081806e80bb1f1c480405989ea22ea023c037005a00ec1408f8904ea3ebc0238fad007600dc0168f8900663e9423b8287098631fc344806f034a24c47984047807600dc7d780331f4a1a246118a59007a3cc47d5808302b61bca016c001005a011c02bc0851ced00b6023800100ae01bc02e802d00ae017400080371f5a09d4045808d1f4a023c61182a11f563ea43608058811f000401b8fae811b00dc798841d08ee07842238fab0f8242d2045c0370d123eba02ec0470002017473b8001010b00dc01d8e7280bb011c000805700ba01be76d80371dad01761728001008e015c02e82b5061a20b419d803702063cc404580850fca3e9202ecb7f1f4d015e000803a808f0004023803b020a2dfc76b4047898600b60008bbb000200ec0b5802d004a011c000838f00de0b1c02b865500ba3e6c7df8df7011e3ec42228347100a1b041288fc102323ef202ec38f004a1954000808f021a192c36281051daa3b640718dca805b000401d816b008e00041c7802d00ae01740468f9b1afe3ec415d84771bee09d404d408d8002011c02b805d031e0e3c01682bb0636058404981051daa3b6423b80c280bb015c00086ed031e3f02023c0010076011c05d816a808f000401d816b00ae000401689fd00ba09d4023808d1f7e37dc7de8d7f1f62037485a8477067102363258247031d0176016815100ad016601d8fad10f241fc437830d1f5e1a1425d4057800230bc0a9800180ae016417282b50e4e0004416833b12c6023402e808509b2059c3dd405d80ae016417282b5105a258c3248543009601744f58305226a065c18e83710486396412781c280bb015c02c882d0676258c0258037070206540818e4f1c9a34e433b84730a4e392a02cc0570096016402e8689014e02b474a8ea90aba371c29a87971a9902b602b804b00ba1a2401b8e9e814f00dc0e4405d80ba029c0258e5880bb015c0258059014e02b402e8e4b1c9e0a8472b8e53065a1b046118e54815b029c02b8059009600dc2c78a0d118a1a14908843509c636dc0668e4a814f015c0e1804b038a01640258057006e452c2c78a0d118a1a143af9211086a28ac271843f026220dc2ca8dbc80bb00dc7264059912e015a025c05700961a24056805d01a2052c02c80a70a2613842b682751e2e105c41187051e55029e13a847b10ee2ad491d830d107e0acc3e0907d10be0adc05a80b710061ac425582990bb60d340cf825704121f9c4d9868e80b300dc05c404b80ba015c0688057015a0174025805908f6029c070851309ba1384271856d23021f142e483df0a8e07840748f16814f2dec780405980ba012c0fb8057015a016204ac6c111ed01668a5875f08f6016405381570a26137427187c507c60a847884059814e055c4bc8ef68097015c056805d01e20164768847b02ae144c26e84e109c61f141ee83e307ca0254001800700ce10cc7928d63009627d411887cf0375) (q (ReplayFast.packedGroup 6 0x368403280e480db008c0788f0d0206047c7b340678046389c12b8067062a3a7a033c0231c4e18f480f8257021601ac2c888e90392138426f852f09c60fcc860888a80bb018c0934049805e023c2618faf0d1201bc056402f828205240a0808f009200cc04e806d005e489c0b0834f063a0de41bb833506660174041806703d2005c075890d0149020e04d805da44e0b64166839100d60ca402e801710a500be036802f011e00cc20d8107115901b60368083244e0b34045809b002e06144ee82fd01ca214a04dc96f011e00cc2d38dc68117489c16c82cd00da0e44194805d002e061404589dc80bb02f4047803300ba28a469b4083962a01b4017808f00660e4404d91e9010606145a381370192028c137896d056e444c1e0814704a202fa064c01706521e0c076814704a2027c21f8992810700bc0478033026a020c051c11d1d61020e047803307220ca40a382130e220176341852a805f023c019808300ba00bc9138161172609a2017c08300ba03240478033005e00f43fc402f810601740478033005e0dac08181b4805f09b4041805d0192005c0f48067011e00cc0f1802f0ff225b415b83c104a2038418584e3022e129a02ec0c900ce023c01981850b2203d4071805d007a028a064c067011e00cc1c883290192037c06b812081bf0a5409040c980ce049c1c883290192164407983e501bd020e089808302720456913811513b215ac00883248273023c01987f9026b023c019853912da225415b83c104a2095c2b886830286170a090cd63020635da041c08f006603d40414113811e00cc1c8806b0652058c089828502421c441098d26822701ac1c88329011e00cc14a8d630206169c69340f584da210c036859109c2137c28984e303e1020e3f9880f007a29346e34049813a05040418149022616c400b8023009202ec1c991e91e2e04d461b8ea912da0adc1628103078200e412880e9030a03d209ac0231e2e012400b8da504260f940818039030a214c41e87ba822716c4089411582c20b3413485010aa6255409141138046012478b8e2f04ae29dc10981031b4a00e44bf83151d51020e04e81410b62020a07bc2cd04560782072c139057e05144ee40838292008c04186c3016e044c07282971d750396011835f023e039205bc4450631020e011811501ee3ac413784750a7200f44228083110e02dc09a8f1e81ef008c11b863d179a028c6e3857f0372270429a828707ba15b427a84fb1d6e35343e3814d061e1ae407b84c0822b008c0a5809b02a2047c08a41518046052c24f8e368297008c04783930c7a052c61b853501e6358c08f81c28297023c29a8ddd07f634da0a4c7ad20c2417443c90c903c9051e6d686c31b650506047803a823f005c0318185168e047a099c2db1f81032e43f82e6813b032c00d809d011e0504020409d819604cc00d81470cc6032c099801b028e023c020802302920274127808f0082008c4ed83cf2015027604e90108293023c0208683047a008c7ad81eb1e01051e10e8683047a318a0a1c6b3043504ce065801b0266023c0208023201104e658a8185168e04dc13380be8267023c02081330272050601190048273008c23a8237202225bc0fe84ca8267023c02080231d29032e065801b026604e409dc02313b504e601190108267023c00d80cb1f36023c581413183b23f02095c06b036e15e41df40f981f2405a078c0f1205d03ce0798db2824f0e4c28082cd0c6a276419489aa819704ac0c8812b0036023c092808f0066049a064d1e9072641d4035859101d22c540c284e111821f1c09b81710a5e03b406480cb06f6057a095c08f0256008c00d816e8257006c1c9808f024a04ac61b87b9056e13cc70d412b8036023c09281278c52365a092c03b1f2d048631481031ac5047e8f48b15030a185a023d12b16b9006612d8019008e1a340aa8a71215a44a208ec6c31d75046e31f845502d20ebc8da81e68233139439c883707ba10fc5e04115915a106a089c6c31c81043601b8f6682173d9c07fc1031e1903d609b80f5227903a617180e881f31b0480c40f38d8236d2078c6c1206103a618b82b481c71a0c22d883481c3019c228906680b3051c3048058819b03348ee40dd85920ac4159834f003a061458a89dd174e08cc42940cda2d6214a05ec7ff20b9023e16487b8808f011c5768a7101821a32046c4171ded02260ba817300d21552042c4450ae1018612e81dc808f29c43468bc319f1006e44b801b0046018402381bf0066010404285a1033a006c01181bf006601041c6801f00c2011c07080859f4e1b0c5de8faa808f18dc0468085037e006c02380890036008c01980e2808f006c011803303c63ecc138907f159e0c346be82b3057e011a046c0850036008c0df80611f4e006c0118fa900661f4c88082f1004601048cf866505b2249c6bd40858036008c0df80410066018400f891b1f4e023c0668085020e094c18d81a30b1a4662043c01f0a0a320a030c01b004606fc01d401b912e006a024d0390d864102018c0cd0109006e0df801b177a023c31b801f006211544c1867f090205a45a883790eed00c600d804900620184824899504ae38da030cbbd00c21b0c8288b1f1c81018662685e91c7900c600d8bbd0092023c0f184670062018482490391d6211dc137896d132a0a448fa8ae48063) (ReplayFast.packedGroup 6 0xadc0508681087e009c005800d00723e1c6ff866104ae00c43f9856d0f7a1d8c03f8179003d00e602280a10016235415b831b006215b43b18761003e1d940bc803900ae381412b8b65050900e6272888f0e3d00c602284231092432401886611c0a04b46ff4031808a015c0968f8680571a8c34e84b715e1007e18d8088803718dc345824711aa467c17c831b0d0200ac3b7801b003e00e432680310b1a032a01cc01f0d0223548cf831b048e18dc015801b05f2021c01f8039019500fe31b83f108be2d6200dc01b0636467c123871d0e6615b4055838d0ce218dc050800b013200fc7f68473084a212c84283b907ba0fa46c48a97002a00e42829162807f091c18d80ab233e1c74399856d0eda026400686c301420bcc005402b92a21c743ad401789fe449426e85130ada205a004c009007e00cc0328185002e1a0c538845d03d2027c0f980c1096610b40154033804e002a004c081030a019415f82c5168e04dc1b88009083a061403280170066180402181ad04be1e0a021c6010c12465c3c34033806604440c28065002e039449b40098066044416282bf056e03740c28065002e137c5a3856d026e1eec0458005001100ce16282bf030a0194049803309ea2d1c09b808b061e178c2c381708067024c032804301ca00ca021c2bf030a01942de8605168e099a019c2c5057e061403280170c32024c16680170066010c2884033807e009c049818500ca005c3088505136a10fc01980930c02138c0c2806504764292045c18500ca005c04f82a50c09020615889dd05fa174c2b2806501ca44da004c009008210fc1288569084500fe06e82ed005900260328a9f007e002201cc9a31619003e2c381a3233100361d38eef1e923fe408286891fdd002e07d8fe3001a3f3c01b8fdb00163ba401c808b1716003c7f240399fce1b0c7f180811fd5003e0068fcf006e3f6c30e805f1086361c77488ff07ba040c01c897f162a023c3168ba31fd247a432080e9026e0c0435d8678801b03ec44b8fe2801703dc08a4005800a30da004c00f001a0016002800b001225c202ac03b1f11001601383910c4e02c402a8393014a0012058c00b01c902963118627018a011204ec2c30596027446480a50569026e16483230135019e058908e803b007431c82cf04ba019c0ee408f811e20aa04ec229013902f62a8802c816f009c051808e81630b8406181da815b0b2404d40a583ea0d541128196811f3a3c04780a38b8e00b204ec2bd0e4e0b9441681970b5a0ad40fa82051191023e01b808f1d06027474089190cee3a1204ec08f013a023c0518393014a19c474440a5883a023c01b8e8315e6023c01b91fa8147023c0518e8b014a185474240a5811e028c7458037099e3a0a051c08f1d1a1b0401b8e83082e02767428a7d19c1023e04780230081026e113910a81333b9c0828fdc81233b9c036c1031e81018631c82bd069201b4030408b820a3f8a019c0331fa1019e31c806680bb01747f8408388aa13c415c402f847a00bc7f8406f80763eba002c103000901b6111825d044a1dc453f4067844a09741694025805a009430f8ba9240a0ba202ec1051de5014e0818ee6807b01a4069402f820a00bc7794033820a3b92017c10701423b02015c43b177e10e2013c03300ba00bc0158027007a198c029803d00ce275c216835c80cf00f408285e91b6d014e01e8663071e023c02980d1007a04144eb8d3880a700f40118dc7020a043c727403d80461b0c01e805304de0c544b68257056e04148898ddd12de10b46d9403d8046014c01e90b1020a135457c8f1680a7008c3e5402787de00ac019802f00a6009c01b8271004610b4036803700463ac2013c053005600cc017803700460e3c0478067004e19540fb806f079e412408185b308da0df4787406f806e233a033c037004609c4033806d92da25bc15b9113028d019e138840b1a8d014e0158033005e019c01b8271004638dc12b8053062a08540e38eaa80cf00ac02e8033004600bc01b8067004e38dc12b806f006e095c1428909062a3a82033c037004609c403382132226014c15b896d1b81019e6a68d2f0202368a015c02f03da00bc019805d00560fbc011806c805700bc019805d00ce00bc019802b0106095c03782de8107008c01b8e36805700bc0158033006e0e3c047808304ae0a1403789091e1e040c4be81f681073754081897d1bd101be01180370c86265482440678046019c082806d13ae03f2036c105099a377414280b704da0e7c78b839d087e121c8ca83dd1781019e01180371b5a008c01b821314ee38da02ec03300ba006c09d405d805e00cc011803700364042019c02f00ba023c020806d00ce46540358487071e0ca4019811900de023c0208d8104e22b3c0418fc28067023c0198037026204cc32381ae80cf023c01980668107190c16f406d811e01040358033006e0e3c19482711afe1a0c32b84890266024202ec06d00b901be873816080db0fbc2d886c3011e0962033c08f00363e8a02ec02f04e200dc0478fb107c2023c01b805d0262489c832816080bb023c01b809880930d3c00b85d30092048a017c02f07dd01260c5831c805f00bc024805d004602c202ec08f02d50126017809d0092008c033806d00ba25bc74f406d822a019e011806700da3a7c786826f12da0adc0819113021a))) (q (q (ReplayFast.packedGroup 6 0x8c001801f1c8638bc5cf8ddc803f1f4c011805f000600dc482801f1b4a02b40374033804e002e017800a8063000c01383930c5a1a0c3158645001100560018027001100360018031002a003471e80198032006a006c0150062009c011800d1fea381c3db8a71108611b40288eec802b009c01985950b8e0052019c03100e2058c01185950076004c05140318062000c81e4031804e008c48280311c0e017c47b80391b1500c648280230726171c01d804b00be1eb4023908500362e7c6eb402f882e008e0138022804b000c0b082cd244e140402440238b8e008c012801b805a006c1c99074804b00942e38897006e000c7138faf0c7a4012007c02f003600b4001803f1422313c00782e101020c8409b804d112e1a841548c0701a900be001803f0c3e189453f85c30d461af44f2889708d5003e00d802d040e313c04040058b8e00b400d8069005e00a401b813701020014159800f0f56033c05382a501de161c042801b040e187c31284bf0919003e2f18a53017100162e3802d003600c409e80690052000c15784ed001e15f401982070c3e1894002803d054a0ab434f85c3184247ba002c003006e2a742468005095a04a426e40338b8e00b400d803100520abc007802f006e451c19082a9007a12340018037000a12b426e85f70d4100c60348029056a2ccc10182a9010a00f452980a6805f0c5c89640298e4e0b94416809d003500960128163005100960018037004a3d9a014c0370006407a009c68300d6226403f86110af2160c145820f0052000c31c83a100ce004c65485b7084e2f840304025800600dc07f4023806e130c2e38031112e0174773802f1c0218f40198683047a01b2001c8970005001630187de8007171c013800500060052002c025000a000c0208023006a1a0400380370b1e2c8c506855909c615042f38aab145610fc02d800c80830094002802300061a040038037072619c401a858f164628343e385130a5e138c4b9843508da01047a086dd1e8d010601b82851086040c1de8ee6806b18f400540258006008c00390f8800b000c0038005004a008c8798034804b00140018054800b000c00380050082273c0fb8027043d00160118003009e2c8c0058025000e00d4611800d006e014c0118007079a1b0404a8004809f000c0118007006a144c027800b118a2fc2027c0230006001c01a802518460034027803700a62d9c002c005011d016e41b804f8d820f32012c0070006008c012803583ee23146f04025872619c40118003006e040c012800b1dce2e0c7764025918a3732001c02d041e452c3af914b005a273c00d82a1000e0e4c012861f006a09e40278003243607e40be82ab056a452483a810917fa1b6406a404f939e16a415280ed229227948f74003800e452c016803504f201348e2837f06f2009430f89cf03ee006c1508681006e17b4001806300e6016c06a846d014e1aac2ef848d09622ff4606856d00fa1a7c26e825109c6033415b804f00ea01dc01b81251b26365436089c680ef0d6423f4075806e01d403b83590cb21b7a03bc037024a24b446390030d82400203ac0b306b2196480e404f806e01d403b8e151bf2013c3484077806e305c03b8125125a383a03bc6910cb237d203ac1031a4901ce01b86950822180c2578356809f305c7104035a2961a0410b4025803600b434083930a12009413c82e8804b0e4c340801b0a120b7431589ed106a452c003802d139e07dc05482a1006e081c01282e9082a0a241bc829d05460aac1548063010e031c0d480b9009e03542bd8cc3091a2ff424c8611181a1a8489b8a2f00e623f403b813f006a01d40a78906806b27144d389c9129e23e4097803501cd01de03c807712061aa447d40738f9a01cc4f386a9139901ce0bd807311e624fc485817f1265021e2f18b2901a9013e4e781a9017203542bd8cc317fa013c55489e900e62502042c3c501b1020613c827b026d01fe2c1812a80bb00dc0138fcc800b241402f81031b9a00146a94055804e3e1a026c5e30351011e2c08eb48073001405b402f806e00e200ac03700a9002600a8fd9005e002c0048e0d088a013400b8f950026017401b8fe107a212740478475008e2a9200bc0170012383200bc02f0016017400a863d1fb1005602e804d002a00dc7f0802f0016005c047849d07a1013602e80371fc200bc0058d8d009a19dc7ec402f87a21a0c01740218042046a02cc01b11a10046008805880fb18d405a404b8152012a032c0050179018631c8234803f007c459404d88e60cac2938ff0802f005c02e400980120f42021c0451da500fe2fb828d09bd00e600480908063015c01b8f888057001c4f8401f8052000200dc0290059001e003838d048e006c8a58689008a00840304007804e1a2418d912f008a299c00488d5056e00340038f871fa237fc36189c6800f001c344831b225e0114533800d0142002c00f800911aa467c15b8445010a3814015876500621c7a015c6810ec21d6c015869b06b60a9c0c440318d120c6c897804514ce003400480a10016001c2228e050d860132003c689063644bc022800914ce0034050800b11aa0adc3408039008a3e1c6ff866104ae00c43f987f10ada1ef4858907d00fe01f421083ed02f2036c23680af04d605d474080070079007e344831b225e0114533800911aa) (ReplayFast.packedGroup 4 0x58c7c1810306d50026011803b0002002c00280030d82390405d863d0011002e00180270002006c2814005800600040028009912e03e2002c0230076000c01380010a0600b4721863d050a02ec341816300d62264295807f002203ca000c0050026002404d80230076225c000800d10f21f4c86487a3149a00bc70840098026003444b8027006237fa002c013004e0004004800b162a01ec0024009801218b400688970002025c0fb801900450026006889700260004013802300060024007912f03ee0066081808c801f0c34007836d06f20cdc199801d14fe10ac02c400f80060c7417082b105920bbc00740138002009c009826500161e2401640138002009c005800d0002004c05b83930415004e011800311ee4022000c00103be058c006865b03be058c013801921f1000600f800d002600cc000802d1162025a009c07102c61a0c006803700d6226403f86950025007e03881630d06003401b801f07ba0084035889900fe004e04180330026165409240218046007c1f4864f001a000c019802d0042026c6cb403383be00c62ca85c700a9007e01187ad210a007c11f80b6803f008c3d690850d0601ac44c807f0776144c625400d80462e2c00680310066191431680230006017c3d69085003e01946d28db5173e358a00fc7ad210a)) (q (ReplayFast.packedGroup 1 0x9c0008057020a010a001c0030056005a001c0011dd6040c7a28007002d00060008025022900060008029002900062e380030002002c00286c10012) (ReplayFast.packedGroup 0 0x270002000c00240018b8e000402240058b8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42786 : (runProg 6 (evenMask 217) (s42786,get4 s42786 0) p42786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h61 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s42786 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7738,(R u65 Z19 65)⟩,⟨Z982,Z5198,Z982,Z982⟩,⟨Z1854,Z6130,Z1854,Z1854⟩,⟨(R u112 Z2473 112),Z6962,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z275,Z3773,Z275,Z275⟩,⟨(R (R Z1197 u85 85) u119 119),Z5404,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7097,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z405,Z4760,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5631,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2172 74),(R Z6626 u61 61),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3006,(R (R Z7361 u61 61) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z695,Z4969,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5867,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2331,Z6803,Z2331,Z2331⟩,⟨Z3249,Z7486,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7776,(R u65 Z71 65)⟩,⟨Z1015,Z5250,Z1015,Z1015⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6162,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2507 113),Z7003,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z296,Z3831,Z296,Z296⟩,⟨(R u96 Z1236 96),Z5467,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2041 48),Z6376,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2784 118),Z7145,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4808,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5697,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2204,(R Z6712 u61 61),Z2204,Z2204⟩,⟨Z3045,(R Z7385 u75 75),Z3045,Z3045⟩⟩,⟨⟨Z748,Z5042,Z748,Z748⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨Z2348,(R Z6855 u61 61),Z2348,Z2348⟩,⟨Z3326,Z7529,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3647,(R Z7816 u61 61),Z173⟩,⟨Z1040,Z5291,Z1040,Z1040⟩,⟨Z1925,(R Z6265 u75 75),Z1925,Z1925⟩,⟨(R u113 Z2603 113),(R Z7035 u61 61),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨(R u89 Z1337 89),Z5534,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2079,Z6428,Z2079,Z2079⟩,⟨(R u49 Z2895 49),(R Z7294 u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z590,Z4875,Z590,Z590⟩,⟨(R u96 Z1561 96),Z5765,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2240 u75 75),Z6738,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3101,Z7414,Z3101,Z3101⟩⟩,⟨⟨Z883,Z5093,Z883,Z883⟩,⟨Z1797,Z6022,Z1797,Z1797⟩,⟨(R u112 Z2387 112),Z6894,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3385,(R Z7551 u61 61),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z193,Z3719,Z193,Z193⟩,⟨Z1138,Z5338,Z1138,Z1138⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨Z2660,Z7073,Z2660,Z2660⟩⟩,⟨⟨Z366,Z4620,Z366,Z366⟩,⟨(R u89 Z1397 89),Z5569,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6572,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2971 u50 50),(R Z7318 u75 75),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z648,Z4926,Z648,Z648⟩,⟨(R u96 Z1608 96),Z5824,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2279 112),(R Z6777 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u121 121),Z7455,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z934 u81 81),Z5156,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,Z6074,Z1820,Z1820⟩,⟨(R u112 Z2430 112),Z6933,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,(R Z7604 u61 61),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R Z7747 u61 61),(R u65 Z27 65)⟩,⟨(R Z986 u81 81),Z5213,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1859,Z6138,Z1859,Z1859⟩,⟨(R u112 Z2477 112),Z6968,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z282,Z3799,Z282,Z282⟩,⟨Z1201,Z5414,Z1201,Z1201⟩,⟨Z2018,(R Z6347 u61 61),Z2018,Z2018⟩,⟨(R u118 Z2770 118),Z7101,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u74 Z496 74),Z4774,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u96 Z1457 96),Z5651,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2179,Z6644,Z2179,Z2179⟩,⟨Z3015,(R Z7367 u75 75),Z3015,Z3015⟩⟩,⟨⟨Z706,Z4993,Z706,Z706⟩,⟨(R u96 Z1657 96),(R Z5891 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,Z6811,Z2335,Z2335⟩,⟨Z3264,Z7492,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7784,(R u65 Z126 65)⟩,⟨Z1019,Z5267,Z1019,Z1019⟩,⟨Z1900,(R Z6238 u75 75),Z1900,Z1900⟩,⟨(R u113 Z2516 113),Z7009,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3850,Z300,Z300⟩,⟨(R u96 Z1244 96),Z5480,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z6396,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 Z2796 55),(R Z7151 u61 61),(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u9 Z515 9),Z4818,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1532 32),Z5706,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2209,Z6718,Z2209,Z2209⟩,⟨(R Z3049 u121 121),(R (R Z7396 u61 61) u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z773 u75 75),Z5062,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1760,Z5990,Z1760,Z1760⟩,⟨(R u48 Z2359 48),Z6866,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7533,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z177,Z3661,(R Z7822 u61 61),Z177⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5304,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1948 u54 54),(R Z6270 u75 75),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2616 113),(R Z7055 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5547,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u9 Z2087 9),Z6534,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2947,(R Z7300 u75 75),Z2947,Z2947⟩⟩,⟨⟨(R Z616 u75 75),Z4902,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1578 32),Z5773,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2248 48),Z6742,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3135,Z7420,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5099,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1801,Z6030,Z1801,Z1801⟩,⟨Z2401,(R Z6917 u75 75),Z2401,Z2401⟩,⟨Z3394,(R Z7565 u61 61),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3756,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1142 u85 85),Z5360,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1970 118),Z6314,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2669,Z7079,Z2669,Z2669⟩⟩,⟨⟨Z379,Z4734,Z379,Z379⟩,⟨(R u32 Z1414 32),Z5574,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,Z6580,Z2153,Z2153⟩,⟨Z2988,(R Z7324 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z659,Z4930,Z659,Z659⟩,⟨(R u32 Z1639 32),Z5832,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2286 112),Z6783,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3182 u54 54) u61 61),Z7461,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5164,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1828,Z6094,Z1828,Z1828⟩,⟨(R u112 Z2434 112),Z6939,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,Z7610,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3525,(R Z7753 u61 61),(R u74 (R u65 Z63 65) 74)⟩,⟨Z991,Z5225,Z991,Z991⟩,⟨Z1865,Z6143,Z1865,Z1865⟩,⟨(R u112 Z2481 112),Z6993,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨(R u32 Z1215 32),Z5423,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2026 u119 119),Z6362,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2776 118),Z7129,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z501 74),Z4784,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5669,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2183,Z6662,Z2183,Z2183⟩,⟨(R Z3025 u51 51),(R Z7371 u75 75),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z721,Z5015,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5942,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2339,Z6842,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7498,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7796 u61 61),Z141⟩,⟨Z1025,Z5276,Z1025,Z1025⟩,⟨Z1912,(R Z6243 u75 75),Z1912,Z1912⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3855,Z320,Z320⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5507,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z6412,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z7157 u61 61),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z522,Z4848,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5726,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2223,Z6725,Z2223,Z2223⟩,⟨Z3055,Z7402,Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5067,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨(R u48 Z2363 48),Z6872,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7539,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z185,Z3670,(R Z7841 u61 61),Z185⟩,⟨Z1095,Z5311,Z1095,Z1095⟩,⟨Z1954,(R Z6285 u75 75),Z1954,Z1954⟩,⟨Z2645,(R Z7061 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z348,Z3879,Z348,Z348⟩,⟨(R u74 Z1349 74),Z5559,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u9 Z2096 9),Z6542,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2956,(R (R Z7306 u61 61) u75 75),Z2956,Z2956⟩⟩,⟨⟨Z622,Z4911,Z622,Z622⟩,⟨(R u96 Z1600 96),Z5786,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2255 48),(R Z6765 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3145,Z7445,Z3145,Z3145⟩⟩,⟨⟨Z921,Z5109,Z921,Z921⟩,⟨Z1811,Z6046,Z1811,Z1811⟩,⟨(R u48 Z2405 48),(R Z6923 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7590,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5378,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1988,Z6321,Z1988,Z1988⟩,⟨Z2673,Z7085,Z2673,Z2673⟩⟩,⟨⟨Z386,Z4741,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5581,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z6596,Z2164,Z2164⟩,⟨(R Z2994 u121 121),(R Z7330 u75 75),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z666 u73 73),Z4937,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1645 96),Z5846,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2308,Z6787,Z2308,Z2308⟩,⟨(R u118 Z3193 118),(R Z7467 u61 61),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z967,Z5177,Z967,Z967⟩,⟨Z1845,(R Z6106 u75 75),Z1845,Z1845⟩,⟨(R u48 Z2456 48),(R Z6945 u61 61),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,(R Z7617 u61 61),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3569,(R Z7768 u61 61),(R u65 Z67 65)⟩,⟨Z1003,Z5234,Z1003,Z1003⟩,⟨Z1869,Z6147,Z1869,Z1869⟩,⟨(R u112 Z2485 112),Z6999,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R u32 Z1221 32),Z5433,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6372,Z2030,Z2030⟩,⟨(R u118 Z2780 118),Z7139,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z505 74),Z4801,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 Z1505 89),Z5684,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2199,(R Z6672 u61 61),Z2199,Z2199⟩,⟨Z3035,(R Z7377 u75 75),Z3035,Z3035⟩⟩,⟨⟨Z739,Z5028,Z739,Z739⟩,⟨(R (R Z1733 u33 33) u50 50),Z5960,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2343,Z6848,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7523,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7802 u61 61),Z161⟩,⟨Z1036,Z5284,Z1036,Z1036⟩,⟨Z1920,(R Z6258 u75 75),Z1920,Z1920⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7024,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z329,Z3860,Z329,Z329⟩,⟨(R (R Z1330 u10 10) u25 25),Z5524,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2071 112),Z6420,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2878 118),Z7170,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z565,Z4863,Z565,Z565⟩,⟨(R u96 Z1556 96),Z5749,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2236,(R Z6732 u75 75),Z2236,Z2236⟩,⟨Z3078,Z7408,Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5083,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6006,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2377 112),Z6886,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,(R Z7545 u61 61),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z189,Z3704,Z189,Z189⟩,⟨(R Z1121 u54 54),Z5332,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1958 118),(R (R Z6290 u61 61) u75 75),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7067 u61 61) u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z352,Z4236,Z352,Z352⟩,⟨Z1360,Z5563,Z1360,Z1360⟩,⟨Z2110,Z6560,Z2110,Z2110⟩,⟨Z2965,(R Z7312 u75 75),Z2965,Z2965⟩⟩,⟨⟨(R u9 Z631 9),Z4916,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1604 96),Z5810,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2269 112),(R Z6771 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u121 121),Z7451,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z930 u81 81),Z5140,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1815,Z6064,Z1815,Z1815⟩,⟨(R u48 Z2410 48),(R Z6929 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R Z7596 u61 61),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z267,Z3765,Z267,Z267⟩,⟨Z1180,Z5393,Z1180,Z1180⟩,⟨(R u55 Z1994 55),Z6326,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2677,Z7089,Z2677,Z2677⟩⟩,⟨⟨Z398,Z4753,Z398,Z398⟩,⟨(R u96 Z1440 96),Z5585,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,Z6608,Z2168,Z2168⟩,⟨Z2999,(R Z7355 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4954,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5857,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,Z6796,Z2326,Z2326⟩,⟨Z3211,(R Z7473 u61 61),Z3211,Z3211⟩⟩,⟨⟨Z971,Z5185,Z971,Z971⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨(R u48 Z2465 48),Z6953,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3500,(R Z7631 u61 61),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3509,Z7739,(R u65 Z20 65)⟩,⟨(R Z983 u81 81),Z5203,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1856,Z6132,Z1856,Z1856⟩,⟨(R u112 Z2474 112),Z6963,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z276,Z3774,Z276,Z276⟩,⟨(R (R Z1198 u85 85) u119 119),Z5405,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2010,Z6344,Z2010,Z2010⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7098,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4764,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1451 96),Z5642,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2176,(R Z6628 u61 61),Z2176,Z2176⟩,⟨Z3009,(R Z7362 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R Z697 u10 10),Z4971,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),Z5870,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,(R Z6805 u61 61),Z2332,Z2332⟩,⟨(R Z3259 u119 119),(R Z7487 u61 61),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7779,(R u65 Z115 65)⟩,⟨Z1016,Z5253,Z1016,Z1016⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6166 u61 61),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2509 113),Z7006,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z297,Z3842,Z297,Z297⟩,⟨(R u96 Z1238 96),Z5470,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2044 48),Z6378,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2785 118),Z7146,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4812,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5701,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2205,Z6713,Z2205,Z2205⟩,⟨(R Z3046 u121 121),(R Z7386 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z765,Z5053,Z765,Z765⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨(R u48 Z2349 48),Z6856,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R Z7530 u61 61),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z174,Z3649,(R Z7817 u61 61),Z174⟩,⟨Z1041,Z5293,Z1041,Z1041⟩,⟨Z1929,(R Z6266 u75 75),Z1929,Z1929⟩,⟨(R u113 Z2604 113),(R Z7036 u61 61),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z336,Z3868,Z336,Z336⟩,⟨(R u89 Z1338 89),Z5538,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨(R u49 Z2901 49),(R Z7297 u75 75),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z591 u10 10),Z4882,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1575 32),Z5766,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2241 u75 75),Z6739,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3103,Z7415,Z3103,Z3103⟩⟩,⟨⟨Z894,Z5094,Z894,Z894⟩,⟨Z1798,Z6024,Z1798,Z1798⟩,⟨(R u112 Z2388 112),Z6895,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3388,Z7554,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1139 118),Z5339,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1966 118),Z6300,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2661,Z7074,Z2661,Z2661⟩⟩,⟨⟨Z375,Z4720,Z375,Z375⟩,⟨(R u89 Z1399 89),Z5570,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2136,Z6574,Z2136,Z2136⟩,⟨Z2984,(R (R Z7319 u61 61) u75 75),Z2984,Z2984⟩⟩,⟨⟨Z652,Z4927,Z652,Z652⟩,⟨(R u32 Z1633 32),Z5825,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2280 112),(R (R Z6778 u61 61) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u121 121),Z7458,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z936,Z5157,Z936,Z936⟩,⟨Z1821,Z6076,Z1821,Z1821⟩,⟨(R u112 Z2431 112),Z6936,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3458,Z7605,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3519,Z7748,(R u65 Z30 65)⟩,⟨(R Z988 u81 81),Z5214,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1860,Z6140,Z1860,Z1860⟩,⟨(R u112 Z2478 112),Z6969,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨(R u32 Z1203 32),Z5415,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,(R Z6348 u61 61),Z2021,Z2021⟩,⟨(R u118 Z2773 118),Z7104,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u74 Z497 74),Z4775,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1458 96),Z5662,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2180 74),Z6646,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3018,(R Z7368 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z714 74),Z4994,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1658 96),Z5918,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2336,Z6812,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7493,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7785,(R u65 Z127 65)⟩,⟨Z1021,Z5269,Z1021,Z1021⟩,⟨Z1901,(R Z6240 u75 75),Z1901,Z1901⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7010,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z308,Z3852,Z308,Z308⟩,⟨(R u96 Z1245 96),Z5484,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6398 u61 61),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2797 55),Z7152,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u9 Z516 9),Z4820,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1533 32),Z5707,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2212,Z6721,Z2212,Z2212⟩,⟨(R Z3051 u121 121),(R (R Z7397 u61 61) u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z774,Z5063,Z774,Z774⟩,⟨Z1761,Z5992,Z1761,Z1761⟩,⟨(R u48 Z2360 48),Z6867,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7536,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z180,Z3663,Z7830,Z180⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5305,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1950 u54 54),(R Z6272 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2617 113),(R Z7058 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z344,Z3876,Z344,Z344⟩,⟨(R u89 Z1342 89),Z5548,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u9 Z2090 9),Z6536,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2949,(R Z7301 u75 75),Z2949,Z2949⟩⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨(R u32 Z1580 32),Z5775,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2249 48),Z6746,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3139,Z7421,Z3139,Z3139⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5101,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1808,(R Z6038 u75 75),Z1808,Z1808⟩,⟨(R u48 Z2402 48),(R Z6918 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R Z7566 u61 61),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z5362,Z1148,Z1148⟩,⟨Z1972,Z6316,Z1972,Z1972⟩,⟨Z2670,Z7080,Z2670,Z2670⟩⟩,⟨⟨Z380,Z4735,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5576,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2158 u10 10),Z6590,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2989,(R Z7325 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z660,Z4932,Z660,Z660⟩,⟨(R u32 Z1642 32),Z5834,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2287 112),Z6784,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3184 u54 54),Z7462,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5166,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z6096,Z1834,Z1834⟩,⟨(R u112 Z2435 112),Z6940,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,(R Z7611 u61 61),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3531,Z7756,(R u65 Z64 65)⟩,⟨Z992,Z5227,Z992,Z992⟩,⟨Z1866,Z6144,Z1866,Z1866⟩,⟨(R u112 Z2482 112),Z6994,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5425,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2027 u119 119),Z6364,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 Z2777 118),Z7130,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z502 74),Z4785,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1498 89),Z5671,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2189,Z6664,Z2189,Z2189⟩,⟨Z3031,(R Z7374 u75 75),Z3031,Z3031⟩⟩,⟨⟨Z724,Z5016,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2340,Z6845,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7499,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z7797,Z158⟩,⟨Z1027,Z5277,Z1027,Z1027⟩,⟨Z1917,(R Z6244 u75 75),Z1917,Z1917⟩,⟨(R u113 Z2552 113),Z7019,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3856,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5513,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6414,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z7160,Z2840,Z2840⟩⟩,⟨⟨(R u9 Z524 9),Z4850,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1547 96),Z5744,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2226,Z6728,Z2226,Z2226⟩,⟨Z3056,Z7403,Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5068,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z6000,Z1770,Z1770⟩,⟨(R u48 Z2364 48),(R Z6882 u61 61),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7540,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z186,Z3672,(R Z7842 u61 61),Z186⟩,⟨(R u21 Z1096 21),Z5328,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1955,(R Z6286 u75 75),Z1955,Z1955⟩,⟨Z2646,(R Z7062 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z349,Z3880,Z349,Z349⟩,⟨(R u74 Z1350 74),Z5560,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u9 Z2099 9),Z6544,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2958,(R Z7307 u75 75),Z2958,Z2958⟩⟩,⟨⟨(R u9 Z625 9),Z4912,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1601 96),Z5787,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2259 48),(R Z6766 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3146,Z7446,Z3146,Z3146⟩⟩,⟨⟨Z923,Z5111,Z923,Z923⟩,⟨Z1812,Z6048,Z1812,Z1812⟩,⟨(R u48 Z2406 48),(R Z6924 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7591,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,⟨(R u21 Z1162 21),Z5380,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u55 Z1989 55),Z6322,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2674,Z7086,Z2674,Z2674⟩⟩,⟨⟨Z389,Z4742,Z389,Z389⟩,⟨(R u32 Z1430 32),Z5582,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,(R Z6600 u61 61),Z2165,Z2165⟩,⟨(R Z2995 u121 121),(R (R Z7331 u61 61) u75 75),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4938,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1646 96),Z5847,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,⟨(R u118 Z3201 118),Z7468,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z968,Z5182,Z968,Z968⟩,⟨Z1846,(R Z6108 u75 75),Z1846,Z1846⟩,⟨(R u48 Z2457 48),Z6946,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7620,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3594,Z7769,(R u65 Z68 65)⟩,⟨Z1004,Z5242,Z1004,Z1004⟩,⟨Z1870,Z6148,Z1870,Z1870⟩,⟨(R u112 Z2487 112),(R Z7000 u61 61),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5453,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6373,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2781 118),Z7142,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4802,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1511 89),Z5686,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2200,Z6704,Z2200,Z2200⟩,⟨Z3042,(R Z7380 u75 75),Z3042,Z3042⟩⟩,⟨⟨Z741,Z5032,Z741,Z741⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5966 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2344,Z6849,Z2344,Z2344⟩,⟨Z3318,Z7524,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3642,Z7805,(R (R Z164 u2 2) u3 3)⟩,⟨Z1037,Z5286,Z1037,Z1037⟩,⟨Z1922,(R Z6260 u75 75),Z1922,Z1922⟩,⟨(R u113 Z2556 113),Z7025,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3861,Z330,Z330⟩,⟨(R Z1333 u10 10),Z5526,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2073 112),Z6422,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 Z2879 118),(R Z7171 u61 61),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z573,Z4867,Z573,Z573⟩,⟨(R u96 Z1557 96),Z5751,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2237 u75 75),Z6733,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3080,Z7409,Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5088,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6008,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2378 112),Z6888,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,Z7546,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z190,Z3708,Z190,Z190⟩,⟨Z1133,Z5334,Z1133,Z1133⟩,⟨Z1959,(R (R Z6292 u61 61) u75 75),Z1959,Z1959⟩,⟨(R (R Z2650 u50 50) u51 51),Z7068,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z4392,Z353,Z353⟩,⟨Z1380,Z5564,Z1380,Z1380⟩,⟨(R Z2130 u121 121),Z6564,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z2967 u50 50),(R Z7313 u75 75),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z634,Z4921,Z634,Z634⟩,⟨(R u96 Z1605 96),Z5813,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2273 112),(R Z6772 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u121 121),(R Z7452 u61 61),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z931 u81 81),Z5143,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1817,Z6066,Z1817,Z1817⟩,⟨(R u48 Z2411 48),(R Z6930 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7597,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3767,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1191,Z5394,Z1191,Z1191⟩,⟨(R u55 Z1996 55),Z6328,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2678,Z7092,Z2678,Z2678⟩⟩,⟨⟨Z401,Z4754,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5597,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2169 74),Z6620,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3000,(R Z7356 u75 75),Z3000,Z3000⟩⟩,⟨⟨Z680,Z4956,Z680,Z680⟩,⟨(R u96 Z1650 96),Z5859,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2327,Z6797,Z2327,Z2327⟩,⟨(R u55 Z3228 55),Z7476,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z972,Z5186,Z972,Z972⟩,⟨Z1851,Z6116,Z1851,Z1851⟩,⟨(R u48 Z2469 48),Z6956,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3501,(R Z7632 u61 61),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R Z7740 u61 61),(R u65 Z23 65)⟩,⟨(R Z984 u81 81),Z5205,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1857,Z6134,Z1857,Z1857⟩,⟨(R u112 Z2475 112),Z6964,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z277,Z3793,Z277,Z277⟩,⟨(R Z1199 u119 119),Z5407,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2014,(R Z6345 u61 61),Z2014,Z2014⟩,⟨(R u113 Z2724 113),Z7099,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4767,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1452 96),Z5646,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2177 74),Z6630,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3011,(R Z7363 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u74 Z702 74),Z4973,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1655 96),Z5871,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,Z6808,Z2333,Z2333⟩,⟨(R Z3261 u119 119),(R Z7488 u61 61),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7780,(R u65 Z117 65)⟩,⟨Z1017,Z5257,Z1017,Z1017⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6168 u61 61),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2511 113),Z7007,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z298,Z3847,Z298,Z298⟩,⟨(R u96 Z1241 96),Z5472,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2045 48),Z6380,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2786 118),Z7149,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u74 Z511 74),Z4816,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1530 32),Z5702,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2207,(R Z6715 u75 75),Z2207,Z2207⟩,⟨(R Z3047 u121 121),(R (R Z7387 u61 61) u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z771 u75 75),Z5055,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1753,Z5978,Z1753,Z1753⟩,⟨(R u48 Z2350 48),(R Z6862 u61 61),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,Z7531,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z175,Z3651,Z7820,Z175⟩,⟨(R u21 Z1044 21),Z5298,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1931,(R Z6267 u75 75),Z1931,Z1931⟩,⟨(R u113 Z2605 113),(R Z7053 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z3873,Z341,Z341⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5541,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2084,Z6444,Z2084,Z2084⟩,⟨(R u49 Z2907 49),(R Z7298 u75 75),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 Z605 74),Z4888,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1576 32),Z5767,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2243 48),Z6740,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3104,Z7416,Z3104,Z3104⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5096,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1799,(R Z6026 u61 61),Z1799,Z1799⟩,⟨(R u112 Z2389 112),Z6899,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3390,(R Z7556 u61 61),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3735,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1140 118),Z5353,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1967 118),Z6310,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2662,Z7075,Z2662,Z2662⟩⟩,⟨⟨Z377,Z4728,Z377,Z377⟩,⟨(R u89 Z1401 89),Z5571,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2144,Z6576,Z2144,Z2144⟩,⟨Z2985,(R Z7322 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z653,Z4928,Z653,Z653⟩,⟨(R u32 Z1634 32),Z5827,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2281 112),Z6779,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z7459,Z3158,Z3158⟩⟩,⟨⟨Z941,Z5160,Z941,Z941⟩,⟨Z1822,Z6080,Z1822,Z1822⟩,⟨(R u112 Z2432 112),Z6937,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7606,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3521,Z7751,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z989,Z5217,Z989,Z989⟩,⟨Z1863,Z6141,Z1863,Z1863⟩,⟨(R u112 Z2479 112),(R Z6970 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z284,Z3820,Z284,Z284⟩,⟨(R u32 Z1209 32),Z5416,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2024 u119 119),Z6350,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2774 118),Z7105,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 Z498 74),Z4778,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1466,Z5666,Z1466,Z1466⟩,⟨(R u74 Z2181 74),Z6648,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3021 u51 51),(R (R Z7369 u61 61) u75 75),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u74 Z715 74),Z5001,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5922,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2337,(R Z6817 u61 61),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7494,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7794,(R u65 Z130 65)⟩,⟨Z1022,Z5271,Z1022,Z1022⟩,⟨Z1905,(R Z6241 u75 75),Z1905,Z1905⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7014,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z309,Z3853,Z309,Z309⟩,⟨(R u96 Z1247 96),Z5487,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6400 u61 61),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2807 55),Z7155,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z518,Z4822,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5720,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2217,Z6722,Z2217,Z2217⟩,⟨Z3052,Z7398,Z3052,Z3052⟩⟩,⟨⟨(R Z775 u75 75),Z5064,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1762,Z5994,Z1762,Z1762⟩,⟨(R u48 Z2361 48),(R Z6868 u61 61),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7537,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z183,Z3665,(R Z7831 u61 61),Z183⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5306,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,(R Z6282 u75 75),Z1951,Z1951⟩,⟨(R Z2626 u119 119),(R Z7059 u75 75),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z345,Z3877,Z345,Z345⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5550,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u9 Z2093 9),Z6538,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2950,(R Z7304 u75 75),Z2950,Z2950⟩⟩,⟨⟨(R u9 Z619 9),Z4905,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1582 32),Z5776,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2253 48),(R Z6747 u61 61),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3140,(R Z7422 u61 61),Z3140,Z3140⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5106,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1809,Z6042,Z1809,Z1809⟩,⟨(R u48 Z2403 48),(R Z6919 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,Z7588,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u55 Z1155 55),Z5374,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,⟨Z2671,(R Z7081 u61 61),Z2671,Z2671⟩⟩,⟨⟨Z382,Z4736,Z382,Z382⟩,⟨(R u32 Z1420 32),Z5577,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2159 u10 10),Z6592,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2991,(R Z7326 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z664,Z4933,Z664,Z664⟩,⟨(R u96 Z1643 96),Z5836,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨(R u118 Z3189 118),Z7465,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5167,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1839,(R Z6098 u61 61),Z1839,Z1839⟩,⟨(R u112 Z2436 112),Z6943,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z7612,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3564,(R Z7758 u61 61),(R u65 Z65 65)⟩,⟨Z993,Z5230,Z993,Z993⟩,⟨Z1867,Z6145,Z1867,Z1867⟩,⟨(R u112 Z2483 112),Z6995,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5427,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u119 119),Z6368,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 Z2778 118),(R Z7136 u61 61),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z503 74),Z4789,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u89 Z1499 89),Z5679,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2193,Z6666,Z2193,Z2193⟩,⟨Z3032,(R Z7375 u75 75),Z3032,Z3032⟩⟩,⟨⟨Z735,Z5020,Z735,Z735⟩,⟨Z1712,Z5956,Z1712,Z1712⟩,⟨Z2341,Z6846,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7500 u61 61),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z7800,Z159⟩,⟨Z1031,Z5279,Z1031,Z1031⟩,⟨Z1918,(R Z6254 u75 75),Z1918,Z1918⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7020,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3857,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5514,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6416,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2847 55),Z7161,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R u9 Z525 9),Z4859,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1548 96),Z5745,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2227,Z6729,Z2227,Z2227⟩,⟨Z3075,Z7404,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5072,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6002,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2375 112),(R Z6883 u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,Z7543,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z187,Z3675,(R Z7852 u61 61),Z187⟩,⟨(R u21 Z1100 21),Z5330,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u118 Z1956 118),(R Z6287 u75 75),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2647,(R Z7065 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z350,Z3881,Z350,Z350⟩,⟨(R u74 Z1352 74),Z5561,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u9 Z2102 9),Z6546,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2959,(R Z7310 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z628,Z4913,Z628,Z628⟩,⟨(R u96 Z1602 96),Z5795,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2260 48),(R Z6769 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,Z7447,Z3147,Z3147⟩⟩,⟨⟨Z926,Z5114,Z926,Z926⟩,⟨Z1813,Z6050,Z1813,Z1813⟩,⟨(R u48 Z2407 48),(R Z6925 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,Z7594,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5381,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1990,Z6323,Z1990,Z1990⟩,⟨Z2675,Z7087,Z2675,Z2675⟩⟩,⟨⟨Z391,Z4745,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5583,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2166 74),Z6604,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2996 u121 121),(R Z7353 u75 75),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4942,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1647 96),Z5849,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2317,Z6791,Z2317,Z2317⟩,⟨(R u118 Z3202 118),Z7471,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z969,Z5183,Z969,Z969⟩,⟨Z1847,Z6110,Z1847,Z1847⟩,⟨(R u48 Z2461 48),Z6950,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3496,Z7621,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3595,Z7770,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1005,Z5248,Z1005,Z1005⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7001,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨(R u96 Z1232 96),Z5455,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),Z6374,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2782 118),Z7143,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4803,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z5692,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2202,(R Z6708 u61 61),Z2202,Z2202⟩,⟨Z3043,(R Z7381 u75 75),Z3043,Z3043⟩⟩,⟨⟨Z742,Z5035,Z742,Z742⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5970,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2345,Z6850,Z2345,Z2345⟩,⟨Z3320,Z7525,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3644,(R Z7807 u61 61),(R (R Z165 u2 2) u3 3)⟩,⟨Z1038,Z5287,Z1038,Z1038⟩,⟨Z1923,(R Z6262 u75 75),Z1923,Z1923⟩,⟨(R u113 Z2557 113),(R Z7026 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨(R u89 Z1335 89),Z5529,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2074 112),Z6424,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 Z2882 118),(R Z7172 u61 61),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R Z587 u10 10),Z4868,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1558 96),Z5760,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2238 u75 75),Z6734,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3093,(R Z7410 u61 61),Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5091,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6018,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),Z6891,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,Z7549,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z191,Z3710,Z191,Z191⟩,⟨(R u118 Z1134 118),Z5336,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1960 118),Z6294,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7069,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z4512,Z354,Z354⟩,⟨(R u89 Z1388 89),Z5565,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6568 u61 61),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2968 u50 50),(R Z7314 u75 75),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4922,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1606 96),Z5815,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2274 112),(R Z6773 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3154 u121 121),Z7453,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z932 u81 81),Z5147,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨(R u112 Z2428 112),(R (R Z6931 u61 61) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7598,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3769,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1195 u85 85),Z5396,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u55 Z1997 55),Z6338,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2679,Z7093,Z2679,Z2679⟩⟩,⟨⟨Z403,Z4758,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5616,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2170,Z6622,Z2170,Z2170⟩,⟨Z3002,(R Z7359 u75 75),Z3002,Z3002⟩⟩,⟨⟨(R Z692 u10 10),Z4957,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1651 96),Z5861,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2328,Z6798,Z2328,Z2328⟩,⟨(R u55 Z3229 55),Z7477,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z979,Z5189,Z979,Z979⟩,⟨Z1852,Z6118,Z1852,Z1852⟩,⟨(R u48 Z2471 48),(R Z6958 u61 61),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3503,Z7733,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3512,Z7741,(R u65 Z24 65)⟩,⟨(R Z985 u81 81),Z5211,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1858,Z6136,Z1858,Z1858⟩,⟨(R u112 Z2476 112),Z6965,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨(R (R Z1200 u85 85) u119 119),Z5412,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2016,(R Z6346 u61 61),Z2016,Z2016⟩,⟨(R u118 Z2764 118),Z7100,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4769,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1456 96),Z5649,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2178 74),Z6632,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3012,(R Z7364 u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u74 Z704 74),Z4992,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1656 96),Z5879,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2334,Z6810,Z2334,Z2334⟩,⟨(R Z3262 u119 119),Z7491,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R Z7781 u61 61),(R u65 Z118 65)⟩,⟨Z1018,Z5263,Z1018,Z1018⟩,⟨Z1899,(R Z6234 u75 75),Z1899,Z1899⟩,⟨(R u113 Z2513 113),(R Z7008 u61 61),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z299,Z3848,Z299,Z299⟩,⟨(R u96 Z1242 96),Z5473,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z6392,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2795 55),Z7150,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u9 Z513 9),Z4817,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1531 32),Z5704,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2208,Z6716,Z2208,Z2208⟩,⟨(R Z3048 u121 121),(R Z7395 u75 75),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z772 u75 75),Z5058,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨(R u48 Z2351 48),Z6863,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z176,Z3653,Z7821,Z176⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5303,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R Z1945 u54 54),(R Z6268 u75 75),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2615 113),(R Z7054 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z342,Z3874,Z342,Z342⟩,⟨(R u89 Z1340 89),Z5543,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2086,(R Z6448 u61 61),Z2086,Z2086⟩,⟨Z2946,(R Z7299 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z606 74),Z4900,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1577 32),Z5770,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2247 48),Z6741,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3134,Z7417,Z3134,Z3134⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5097,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1800,(R Z6028 u61 61),Z1800,Z1800⟩,⟨(R u112 Z2390 112),(R Z6900 u61 61),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7564,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3741,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1141 118),Z5359,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1969 118),Z6312,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2664,Z7076,Z2664,Z2664⟩⟩,⟨⟨Z378,Z4733,Z378,Z378⟩,⟨(R Z1411 u75 75),Z5573,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2150,Z6578,Z2150,Z2150⟩,⟨Z2987,(R Z7323 u75 75),Z2987,Z2987⟩⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨(R u32 Z1636 32),Z5831,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2285 112),Z6780,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3181 u61 61),(R Z7460 u61 61),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5161,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1827,Z6092,Z1827,Z1827⟩,⟨(R u112 Z2433 112),Z6938,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,Z7609,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3524,Z7752,(R u65 Z62 65)⟩,⟨Z990,Z5223,Z990,Z990⟩,⟨Z1864,Z6142,Z1864,Z1864⟩,⟨(R u112 Z2480 112),Z6992,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z285,Z3821,Z285,Z285⟩,⟨(R u32 Z1212 32),Z5422,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z6352,Z2025,Z2025⟩,⟨(R u118 Z2775 118),(R Z7106 u61 61),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z499 74),Z4779,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u21 Z1480 21),Z5668,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u74 Z2182 74),(R Z6652 u61 61),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3023 u51 51),(R Z7370 u75 75),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u74 Z716 74),Z5002,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5930,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,Z6841,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7495,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3632,(R Z7795 u61 61),(R Z139 u75 75)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨Z1906,(R Z6242 u75 75),Z1906,Z1906⟩,⟨(R u113 Z2550 113),(R Z7015 u61 61),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨(R u89 Z1281 89),Z5505,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2061 112),Z6410,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z7156,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z519,Z4837,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5724,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2218,Z6724,Z2218,Z2218⟩,⟨Z3054,Z7401,Z3054,Z3054⟩⟩,⟨⟨Z777,Z5065,Z777,Z777⟩,⟨Z1763,Z5996,Z1763,Z1763⟩,⟨(R u48 Z2362 48),Z6871,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R Z7538 u61 61),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z184,Z3668,(R Z7832 u61 61),Z184⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5309,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u118 Z1953 118),(R Z6284 u75 75),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2628,(R Z7060 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z347,Z3878,Z347,Z347⟩,⟨(R u74 Z1347 74),Z5558,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2095,Z6540,Z2095,Z2095⟩,⟨Z2952,(R Z7305 u75 75),Z2952,Z2952⟩⟩,⟨⟨Z621,Z4906,Z621,Z621⟩,⟨(R u96 Z1599 96),Z5785,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2254 48),(R Z6764 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,Z7444,Z3141,Z3141⟩⟩,⟨⟨Z920,Z5107,Z920,Z920⟩,⟨Z1810,Z6044,Z1810,Z1810⟩,⟨(R u48 Z2404 48),(R Z6922 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,Z7589,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3760,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u21 Z1160 21),Z5376,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1978,Z6320,Z1978,Z1978⟩,⟨Z2672,Z7082,Z2672,Z2672⟩⟩,⟨⟨Z385,Z4737,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5580,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u10 10),Z6594,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2993 u121 121),(R Z7329 u75 75),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z665 u73 73),Z4936,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1644 96),Z5842,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2300,Z6786,Z2300,Z2300⟩,⟨(R u118 Z3192 118),Z7466,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5171,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R Z6100 u61 61),Z1843,Z1843⟩,⟨(R u112 Z2437 112),Z6944,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,Z7615,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3566,(R Z7767 u61 61),(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,Z5231,Z999,Z999⟩,⟨Z1868,Z6146,Z1868,Z1868⟩,⟨(R u112 Z2484 112),Z6998,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5430,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2029 u119 119),Z6370,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u118 Z2779 118),Z7138,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z504 74),Z4799,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1504 89),Z5681,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2198,Z6668,Z2198,Z2198⟩,⟨Z3034,(R (R Z7376 u61 61) u75 75),Z3034,Z3034⟩⟩,⟨⟨Z738,Z5023,Z738,Z738⟩,⟨Z1723,Z5958,Z1723,Z1723⟩,⟨Z2342,(R Z6847 u61 61),Z2342,Z2342⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7522,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7801,Z160⟩,⟨Z1034,Z5280,Z1034,Z1034⟩,⟨Z1919,(R Z6256 u75 75),Z1919,Z1919⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7021 u61 61),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3859,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1307,Z5520,Z1307,Z1307⟩,⟨(R u112 Z2070 112),Z6418,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2866 u54 54),(R Z7162 u61 61),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z531,Z4860,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5746,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2229,(R Z6730 u61 61),Z2229,Z2229⟩,⟨Z3077,Z7405,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5073,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6004,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2376 112),(R Z6885 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,Z7544,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z188,Z3703,Z188,Z188⟩,⟨(R u21 Z1101 21),Z5331,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1957,(R Z6288 u75 75),Z1957,Z1957⟩,⟨Z2648,(R Z7066 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z351,Z3886,Z351,Z351⟩,⟨(R u74 Z1353 74),Z5562,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2104 u33 33),Z6548,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2962,(R Z7311 u75 75),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z630 9),Z4915,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1603 96),Z5801,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2261 48),(R Z6770 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3151,Z7450,Z3151,Z3151⟩⟩,⟨⟨Z927,Z5137,Z927,Z927⟩,⟨Z1814,Z6062,Z1814,Z1814⟩,⟨(R u48 Z2408 48),(R Z6926 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7595,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z263,Z3764,Z263,Z263⟩,⟨(R u55 Z1167 55),Z5389,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1993 55),Z6324,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2676,Z7088,Z2676,Z2676⟩⟩,⟨⟨Z392,Z4751,Z392,Z392⟩,⟨(R u32 Z1432 32),Z5584,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,Z6606,Z2167,Z2167⟩,⟨(R Z2997 u121 121),(R Z7354 u75 75),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4952,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1648 96),Z5851,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2318 u61 61),(R Z6792 u61 61),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3207,Z7472,Z3207,Z3207⟩⟩,⟨⟨Z970,Z5184,Z970,Z970⟩,⟨Z1848,Z6112,Z1848,Z1848⟩,⟨(R u48 Z2462 48),Z6952,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3498,(R Z7622 u61 61),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3596,(R Z7775 u61 61),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1010,Z5249,Z1010,Z1010⟩,⟨Z1873,Z6160,Z1873,Z1873⟩,⟨(R u113 Z2506 113),Z7002,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z295,Z3830,Z295,Z295⟩,⟨(R u96 Z1235 96),Z5464,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z6375,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2783 118),(R Z7144 u61 61),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4805,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5693,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2203,(R Z6710 u61 61),Z2203,Z2203⟩,⟨Z3044,(R (R Z7382 u61 61) u75 75),Z3044,Z3044⟩⟩,⟨⟨Z747,Z5041,Z747,Z747⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5972,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2346,Z6854,Z2346,Z2346⟩,⟨Z3322,Z7528,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z172,Z3645,Z7815,Z172⟩,⟨Z1039,Z5288,Z1039,Z1039⟩,⟨Z1924,(R Z6264 u75 75),Z1924,Z1924⟩,⟨(R u113 Z2558 113),Z7034,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3863,Z332,Z332⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5531,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2076 112),Z6426,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2891 u119 119),(R Z7293 u75 75),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z588 u10 10),Z4870,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1560 96),Z5764,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2239 u75 75),Z6735,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3099,Z7413,Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5092,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6020,Z1796,Z1796⟩,⟨(R u112 Z2386 112),Z6892,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,Z7550,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z192,Z3713,Z192,Z192⟩,⟨(R u118 Z1137 118),Z5337,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1962 118),Z6296,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7072,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z357,Z4588,Z357,Z357⟩,⟨(R u89 Z1390 89),Z5568,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6570,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2970 u50 50),(R Z7317 u75 75),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z647,Z4923,Z647,Z647⟩,⟨(R u96 Z1607 96),Z5816,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2275 112),(R Z6776 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3155,Z7454,Z3155,Z3155⟩⟩,⟨⟨(R Z933 u81 81),Z5148,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1819,Z6070,Z1819,Z1819⟩,⟨(R u112 Z2429 112),Z6932,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,Z7603,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3771,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5399,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2004,Z6340,Z2004,Z2004⟩,⟨Z2680,(R Z7094 u61 61),Z2680,Z2680⟩⟩,⟨⟨Z404,Z4759,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2171 74),Z6624,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3005,(R Z7360 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R Z694 u10 10),Z4967,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1652 96),Z5865,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2329,Z6799,Z2329,Z2329⟩,⟨(R Z3234 u61 61),(R Z7478 u61 61),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z980,Z5191,Z980,Z980⟩,⟨Z1853,Z6120,Z1853,Z1853⟩,⟨(R u112 Z2472 112),Z6961,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3505,Z7734,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42786 ok42786)
