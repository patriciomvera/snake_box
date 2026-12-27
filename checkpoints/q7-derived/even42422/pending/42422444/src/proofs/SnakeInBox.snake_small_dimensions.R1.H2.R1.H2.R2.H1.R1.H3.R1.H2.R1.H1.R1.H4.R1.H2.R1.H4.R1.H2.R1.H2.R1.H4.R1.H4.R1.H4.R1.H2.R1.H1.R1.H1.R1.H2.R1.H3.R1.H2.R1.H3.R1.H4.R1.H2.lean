import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s27395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 7527055291976643887128) (lf 11879702695) (lf 11879702695)) (node (lf 12249052440094493458444) (lf 909804099200434188) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803241) (lf 7748542328248197529636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819292327) (lf 9371900838335818137628) (lf 12819292327) (lf 12819292327)) (node (lf 1522266157846519874) (lf 882796797234806822) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675407239156768852) (lf 1126027464285306962) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1261056277933719577) (lf 878304192522305566) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228341807) (lf 8043618178033072422952) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 9076491715581447454732) (lf 1794139) (lf 1794139)) (lf 13946297033705294348346)) (node (node (lf 99517413531813) (lf 6862891436130552741904) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 8043699252721969889338) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 9224317870850037137422) (lf 14967070879) (lf 14967070879)) (lf 3326221))) (node (node (node (lf 11074117765) (lf 3440975) (lf 11074117765) (lf 11074117765)) (node (lf 3288670225) (lf 9371873814539030609944) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 882794047180668942) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174915757) (lf 7748515307749944885286) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639513) (lf 8043591150937750011934) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230532) (lf 891820483057057825) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9298262528114529304756)) (node (node (lf 120407194837147) (lf 981880382318559267) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 9371900844932887904296) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 9224119711366920847372) (lf 121510733373595) (lf 121510733373595)) (lf 14020102025499227619388)) (node (node (lf 1035923583082487942) (lf 7379481334988652527632) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 9371873840927309676616) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194915959185433296928) (lf 7453232287984164061210) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522845))) (node (node (node (lf 4899282949) (lf 3539291) (lf 4899282949) (lf 4899282949)) (node (lf 12483739828) (lf 9297870667660967264284) (lf 12483739828) (lf 12483739828)) (node (lf 14966972619) (lf 882794047985975322) (lf 14966972619) (lf 14966972619)) (node (lf 17114652879) (lf 9002956955159259398182) (lf 17114652879) (lf 17114652879))) (node (node (lf 936845490254913678) (lf 783705503086960656) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1548475) (lf 8043699237328807100446) (lf 1548475) (lf 1548475)) (node (lf 12617996333166656897094) (lf 1157559257941311558) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 136905775308983)) (node (node (lf 12684861581) (lf 1144024269602144328) (lf 12684861581) (lf 12684861581)) (node (lf 1548465) (lf 7379508373079091216430) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 7231817309306648477710) (lf 8389369947) (lf 8389369947)) (lf 2105473)) (node (node (lf 1044936280432255140) (lf 9372062961325334003728) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128107668906181) (lf 9371909876321398472788) (lf 128107668906181) (lf 128107668906181)) (node (lf 876579) (lf 9224263834251578359834) (lf 876579) (lf 876579)) (lf 3457325))) (node (node (node (lf 42332338626571) (lf 3391851) (lf 42332338626571) (lf 42332338626571)) (node (lf 16443220149) (lf 9371765730346996776988) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 747687706754334756) (lf 7583965201) (lf 7583965201)) (node (lf 16175145137) (lf 9224317900536851087428) (lf 16175145137) (lf 16175145137))) (node (node (lf 116560313417860) (lf 981891930814890000) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094074909) (lf 7895981175048344272936) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157560360539963508) (lf 5973385289) (lf 5973385289)) (lf 9445854497302812360920)) (node (node (lf 270365) (lf 1144046259834699888) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 9371900851529957670964) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 7453232281387094294542) (lf 14832738461) (lf 14832738461)) (lf 3318163)) (node (node (lf 1417381) (lf 7600815246673852039192) (lf 1417381) (lf 1417381)) (node (lf 58829979607051) (lf 88520082333708) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443547845) (lf 7748380198661611896868) (lf 16443547845) (lf 16443547845)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 12819226767) (lf 7379508360984463310872) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082829) (lf 141302814572556) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063144) (lf 9224281854147646013476) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25840603766799) (lf 3539321) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577454263) (lf 9371927859933582409756) (lf 16577454263) (lf 16577454263)) (node (lf 133605361377491) (lf 909818394999078950) (lf 133605361377491) (lf 133605361377491)) (lf 139104664576213)) (node (node (lf 1269787) (lf 963857187447529502) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9371846801737359360040) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195859) (lf 7453223273088327909388) (lf 67626341195859) (lf 67626341195859)) (lf 139105067229371)) (node (node (lf 1026915284316102788) (lf 6862900443329807499280) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172895966150788) (lf 8043735281518988918842) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587343) (lf 9224480000436622770190) (lf 17114587343) (lf 17114587343)) (lf 3375377))) (node (node (node (lf 13221798021) (lf 3162451) (lf 13221798021) (lf 13221798021)) (node (lf 11879702697) (lf 9372080980121890029592) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 909815644944941070) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980222125) (lf 9224254833649393369126) (lf 16980222125) (lf 16980222125))) (node (node (lf 927837190414786694) (lf 3539327) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622839) (lf 7527109338470707314718) (lf 16711622839) (lf 16711622839)) (node (lf 14832804051) (lf 945863684692525124) (lf 14832804051) (lf 14832804051)) (lf 69827109511223)) (node (node (lf 119857371906203) (lf 981883680853491747) (lf 119857371906203) (lf 119857371906203)) (node (lf 516153) (lf 9372026945722454507560) (lf 516153) (lf 516153)) (node (lf 122610245001371) (lf 7453376395475658784780) (lf 122610245001371) (lf 122610245001371)) (lf 16980599029)) (node (node (lf 2751782949) (lf 8043618164838932889616) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9371927884122838220872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105567) (lf 9076545766473557393434) (lf 2105567) (lf 2105567)) (lf 3178789))) (node (node (node (lf 4899282969) (lf 3440993) (lf 4899282969) (lf 4899282969)) (node (lf 16241868982) (lf 7600815248872875294748) (lf 16241868982) (lf 16241868982)) (node (lf 13893165199) (lf 909815645750247450) (lf 13893165199) (lf 13893165199)) (node (lf 139654084739278) (lf 1108013062823002150) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 14295474329) (lf 837748700024881168) (lf 14295474329) (lf 14295474329)) (node (lf 12819325083) (lf 8043744273325080887326) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 127556906131530) (lf 122609976631495) (lf 122609976631495)) (lf 9150697582724241866934)) (node (node (lf 34636696870927) (lf 1144026463994478659) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 7600959373956556062766) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 9076491716680959082510) (lf 6241820701) (lf 6241820701)) (lf 1056881)) (node (node (lf 1425580) (lf 6420169582758764707864) (lf 1425580) (lf 1425580)) (node (lf 1044953874296258756) (lf 9372081013107238862932) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1876163) (lf 9076707896060143026202) (lf 1876163) (lf 1876163)) (lf 3408175))) (node (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622757) (lf 7822257242551085383708) (lf 12416622757) (lf 12416622757)) (node (lf 14027448465) (lf 891802896977936420) (lf 14027448465) (lf 14027448465)) (node (lf 2007283) (lf 7748542346939895201862) (lf 2007283) (lf 2007283))) (node (node (lf 12282175623) (lf 981891931351760920) (lf 12282175623) (lf 12282175623)) (node (lf 8389107741) (lf 7600842277067709333544) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 6124958620587021942796) (lf 5973286937) (lf 5973286937)) (lf 9445854496202495295672)) (node (node (lf 1319069) (lf 1144052856904466556) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 9372080995515052818484) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 9076545759876487626766) (lf 6376087631) (lf 6376087631)) (lf 3449251)) (node (node (lf 11879686309) (lf 9371702677753190219800) (lf 11879686309) (lf 11879686309)) (node (lf 99740291233317385788735498) (lf 134151224172660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 9224119724561060380708) (lf 16577798375) (lf 16577798375)) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 9371756720948718764056) (lf 1450033) (lf 1450033)) (node (lf 14832738507) (lf 1157560353560641548) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052578913616040) (lf 9224317882944665042980) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961448981879765196810) (lf 3277179) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825655849) (lf 6862945487022662680606) (lf 3825655849) (lf 3825655849)) (node (lf 1089990970954113218) (lf 1157540564095877158) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 139104933028021)) (node (node (lf 50029725442059) (lf 981877083783626787) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341855) (lf 8043699242826365239336) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 9224110704167666089996) (lf 67626072694859) (lf 67626072694859)) (lf 1144052860663513306)) (node (node (lf 10846928735012546469922) (lf 6862945479326081286160) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12027664488512367419458) (lf 9371909862027747311674) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778329) (lf 7453223280784909303834) (lf 778329) (lf 778329)) (lf 3408153))) (node (node (node (lf 1368199) (lf 3293523) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 6862900449926877265948) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588720623630) (lf 127554154512398) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138554572898476) (lf 9002902911963730853926) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 26939175854093) (lf 119859854393379) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416524441) (lf 8855274911780210950174) (lf 12416524441) (lf 12416524441)) (node (lf 16443449557) (lf 141302815031364) (lf 16443449557) (lf 16443449557)) (lf 1684412239320891446)) (node (node (lf 1286173) (lf 1144021519950659638) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 8043618180232095678508) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029675210) (lf 1044946173620207628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345000124)) (node (node (lf 128104984289447) (lf 7896107262643771342864) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436416071) (lf 8043708269816829296716) (lf 5436416071) (lf 5436416071)) (node (lf 2105565) (lf 7748515301152875118618) (lf 2105565) (lf 2105565)) (lf 3326245))) (node (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 1387141674337476644) (lf 8043555121041219354652) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 5436465229) (lf 127554154610714) (lf 5436465229) (lf 5436465229)) (node (lf 139653413453998) (lf 9224480013630762303526) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 12147990661) (lf 918813493921603600) (lf 12147990661) (lf 12147990661)) (node (lf 16845856923) (lf 9371927861033094037534) (lf 16845856923) (lf 16845856923)) (node (lf 16577650899) (lf 127557443002450) (lf 16577650899) (lf 16577650899)) (lf 66528305946681)) (node (node (lf 86441664369572614550798350) (lf 981902372551442467) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9372026949020989390894) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 7453223274187839537166) (lf 14832853205) (lf 14832853205)) (lf 2105585)) (node (node (lf 1351112876781576228) (lf 6862900447727854010392) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 50033081294923) (lf 9372062999808240975958) (lf 50033081294923) (lf 50033081294923)) (node (lf 133056343867586) (lf 1099005862762938394) (lf 133056343867586) (lf 133056343867586)) (lf 3391797))) (node (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443154597) (lf 9297996768450533867548) (lf 16443154597) (lf 16443154597)) (node (lf 16174948553) (lf 909817293339967524) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 1099005865715728454) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905055) (lf 878304192388087836) (lf 14429905055) (lf 14429905055)) (node (lf 16980091067) (lf 7379508369780556333096) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1044913188270882828) (lf 16711885015) (lf 16711885015)) (lf 69827377979451)) (node (node (lf 319523) (lf 6641512492847125954576) (lf 319523) (lf 319523)) (node (lf 11953832472922519257092) (lf 9371909859828724056118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523604055) (lf 9224254820455253835790) (lf 8523604055) (lf 8523604055)) (lf 3383707)) (node (node (lf 1433647) (lf 7527046284777389129752) (lf 1433647) (lf 1433647)) (node (lf 119860459299010) (lf 738678858970333196) (lf 119860459299010) (lf 119860459299010)) (node (lf 1892551) (lf 1044942876695887908) (lf 1892551) (lf 1892551)) (lf 3195205)))) (node (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 7527172385566955733016) (lf 7583703087) (lf 7583703087)) (node (lf 14832738501) (lf 1157515273717448718) (lf 14832738501) (lf 14832738501)) (node (lf 16175112397) (lf 9224471005331995918372) (lf 16175112397) (lf 16175112397))) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825639449) (lf 8043555122140730982430) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 1107976778603741222) (lf 64327135158341) (lf 64327135158341)) (lf 134705544077493)) (node (node (lf 50031738740763) (lf 918829986596020270) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 9150512894450206359592) (lf 17114325179) (lf 17114325179)) (node (lf 104575551798932480008470554) (lf 7748380185467472363532) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1144052310303523002)) (node (node (lf 100617059377319) (lf 8043537100045640073232) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 9371927876426256826426) (lf 118211393167559) (lf 118211393167559)) (node (lf 761889) (lf 9076536759274302636058) (lf 761889) (lf 761889)) (lf 3277083))) (node (node (node (lf 2751602693) (lf 3359063) (lf 2751602693) (lf 2751602693)) (node (lf 12550856885) (lf 7822131141761518780444) (lf 12550856885) (lf 12550856885)) (node (lf 114912858300559) (lf 1107974028549603342) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175128751) (lf 9002920926362240368678) (lf 16175128751) (lf 16175128751))) (node (node (lf 5436219409) (lf 711647908310794256) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 7600959365160463040542) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1157536168196784198) (lf 1761367) (lf 1761367)) (lf 140204444672231)) (node (node (lf 10478164998020239958042) (lf 981886979388497978) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564849) (lf 9371846803936382615596) (lf 1564849) (lf 1564849)) (node (lf 9224362949183415074970) (lf 1108013061078171660) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093889002893308837950)) (node (node (lf 8560118009301034123428) (lf 9371873810140984098832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 9371927887421373104206) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777825) (lf 7748524308352129875994) (lf 1777825) (lf 1777825)) (lf 3309863))) (node (node (node (lf 5033287691) (lf 3260771) (lf 5033287691) (lf 5033287691)) (node (lf 1515701) (lf 6862999529118679597084) (lf 1515701) (lf 1515701)) (node (lf 5436448841) (lf 1125988427864424474) (lf 5436448841) (lf 5436448841)) (node (lf 1974505) (lf 9224263857341322543172) (lf 1974505) (lf 1974505))) (node (node (lf 98966516727940) (lf 963849490866135056) (lf 98966516727940) (lf 98966516727940)) (node (lf 4094124077) (lf 7379472340983537303592) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 141303620632692) (lf 5973401685) (lf 5973401685)) (lf 136905775554793)) (node (node (lf 14966579343) (lf 1117012562409111587) (lf 14966579343) (lf 14966579343)) (node (lf 581699) (lf 7600959377255090946100) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 9076536752677232869390) (lf 14832804045) (lf 14832804045)) (lf 3227907)) (node (node (lf 11879686285) (lf 6641584554839210524696) (lf 11879686285) (lf 11879686285)) (node (lf 50032947060747) (lf 9372081016405773746266) (lf 50032947060747) (lf 50032947060747)) (node (lf 15638241445) (lf 9224480007033692536858) (lf 15638241445) (lf 15638241445)) (lf 3473719))) (node (node (node (lf 112711552868493) (lf 3211639) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515703) (lf 9371846795140289593372) (lf 1515703) (lf 1515703)) (node (lf 50033618231379) (lf 141302814769188) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 1099005865984163914) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959279768) (lf 981891931620196380) (lf 117659959279768) (lf 117659959279768)) (node (lf 12684992669) (lf 7896017203845363302440) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 7305604284502109274124) (lf 14564368537) (lf 14564368537)) (lf 69827243630683)) (node (node (lf 10773132750418941878306) (lf 7822104113566684741648) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 125907840344261) (lf 9372080996614564446262) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 7748542316153569624078) (lf 8523603999) (lf 8523603999)) (lf 3326217)) (node (node (lf 1360121175480778766) (lf 6641611576436974796824) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 44535388872717) (lf 882794047046451212) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 7748524313849688014884) (lf 15503777959) (lf 15503777959)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 12819226791) (lf 7600842268271616311320) (lf 12819226791) (lf 12819226791)) (node (lf 12249052440094493409292) (lf 945844441829752844) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132506789159081) (lf 1044946175230820388) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564855) (lf 8855419025868775440412) (lf 1564855) (lf 1564855)) (node (lf 120410953392339) (lf 891803996489564198) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039931916340) (lf 1108019664321953908) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1515673) (lf 900806791725080606) (lf 1515673) (lf 1515673)) (node (lf 4228341791) (lf 7527172394363048755240) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278171) (lf 6125057699778824273932) (lf 51133398278171) (lf 51133398278171)) (lf 13946306040904549089338)) (node (node (lf 125906229502117) (lf 7379400270195359711248) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 8043708259921224646714) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038159) (lf 1099005861957632014) (lf 14967038159) (lf 14967038159)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 7583703081) (lf 9371900836136794882072) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 1157532865903755278) (lf 1695823) (lf 1695823)) (node (lf 16980418765) (lf 1044942876830105638) (lf 16980418765) (lf 16980418765))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 6863008537417445982238) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 891820489163980868) (lf 119311307530437) (lf 119311307530437)) (lf 9298276040562678857908)) (node (node (lf 120409073885339) (lf 981880382318731310) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 8043744278822639026216) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 7305793435686459179020) (lf 122610245066955) (lf 122610245066955)) (lf 114852675792889672658288700)) (node (node (lf 1035927981128999046) (lf 7379508356586416799760) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093634) (lf 9371900862525073948744) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827037) (lf 7748380193164053757978) (lf 1827037) (lf 1827037)) (lf 3359007))) (node (node (node (lf 2751668241) (lf 3318163) (lf 2751668241) (lf 2751668241)) (node (lf 133053390700724) (lf 9371657643955939688476) (lf 133053390700724) (lf 133053390700724)) (node (lf 122609439694991) (lf 1157532866709061658) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114652847) (lf 9076743931454231822374) (lf 17114652847) (lf 17114652847))) (node (node (lf 936845490254913676) (lf 783705504496336912) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12685107355) (lf 8043708244528061857822) (lf 12685107355) (lf 12685107355)) (node (lf 119311441748167) (lf 1126008769299300422) (lf 119311441748167) (lf 119311441748167)) (lf 9372063017957968363734)) (node (node (lf 14832345229) (lf 981896874993221667) (lf 14832345229) (lf 14832345229)) (node (lf 1548449) (lf 7600896323561772761134) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 7305604285601620901902) (lf 6241869853) (lf 6241869853)) (lf 1056895)) (node (node (lf 12550791341) (lf 9372080975723843518480) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769540) (lf 9371927890719907987540) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 194620672196642) (lf 7748542322750639390746) (lf 194620672196642) (lf 194620672196642)) (lf 3506477))) (node (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482917) (lf 7379535384781250838556) (lf 1482917) (lf 1482917)) (node (lf 14027448525) (lf 882795691481792545) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 1099005865581510724) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562887) (lf 756688304778575896) (lf 10671562887) (lf 10671562887)) (node (lf 8389107765) (lf 6715398561528040243240) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 1157562559697469558) (lf 8120901717) (lf 8120901717)) (lf 9445854497302812360888)) (node (node (lf 270361) (lf 1144050657881211000) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 9371909858729212428340) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 7748380186566983991310) (lf 16980353181) (lf 16980353181)) (lf 3326211)) (node (node (lf 12684992653) (lf 7822176175558769311768) (lf 12684992653) (lf 12684992653)) (node (lf 99739700883462732043010058) (lf 88521021857818) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443547813) (lf 1044926384021225508) (lf 16443547813) (lf 16443547813)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 1564847) (lf 7527082313574408159256) (lf 1564847) (lf 1564847)) (node (lf 121509793849541) (lf 1098966829160628236) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855486620552901755048) (lf 1044950573277397028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577388711) (lf 9372026939125384740892) (lf 16577388711) (lf 16577388711)) (node (lf 981902380739748034) (lf 909818392851595302) (lf 981902380739748034) (lf 981902380739748034)) (lf 139104664576181)) (node (node (lf 17044376608779) (lf 963857187447791646) (lf 17044376608779) (lf 17044376608779)) (node (lf 8523341879) (lf 7600977385056530694184) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195851) (lf 7748371178268217606156) (lf 67626341195851) (lf 67626341195851)) (lf 139105067032763)) (node (node (lf 1026919682362613892) (lf 7379409277394614468624) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630279) (lf 9371900854828492554298) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 6125057707475405668378) (lf 14966972575) (lf 14966972575)) (lf 3457297))) (node (node (node (lf 1171591) (lf 3195219) (lf 1171591) (lf 1171591)) (node (lf 11879702673) (lf 6198817663272125448220) (lf 11879702673) (lf 11879702673)) (node (lf 52232104501263) (lf 945844441963970574) (lf 52232104501263) (lf 52232104501263)) (node (lf 138554573095116) (lf 7453376409769309945894) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 927837191354318991) (lf 107212047671312) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 7600896314765679738910) (lf 12416622761) (lf 12416622761)) (node (lf 14295916741) (lf 127556502716449) (lf 14295916741) (lf 14295916741)) (lf 66528440148023)) (node (node (lf 981886983952629915) (lf 981884780365135907) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 9372062974519473537064) (lf 516145) (lf 516145)) (node (lf 138003407855819) (lf 1044943974596919308) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245789)) (node (node (lf 10920724719606218145828) (lf 7527172381168909221904) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 9372026963314640552008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1826977) (lf 9224119719063502241818) (lf 1826977) (lf 1826977)) (lf 3195173))) (node (node (node (lf 1188989885655154692) (lf 3473761) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 1482805) (lf 8043537106642709839900) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 1157536165243994138) (lf 14966972559) (lf 14966972559)) (node (lf 139654084739246) (lf 1126027461332516902) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 12147957893) (lf 900799095143424016) (lf 12147957893) (lf 12147957893)) (node (lf 16845889723) (lf 8855419026968287068190) (lf 16845889723) (lf 16845889723)) (node (lf 14967038163) (lf 141302815080522) (lf 14967038163) (lf 14967038163)) (lf 9372063017957162926262)) (node (node (lf 52228882915343) (lf 963883575726948419) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 7822320302841473335342) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 6125057700878335901710) (lf 8389369933) (lf 8389369933)) (lf 2105599)) (node (node (lf 1523884) (lf 6862891440528599253016) (lf 1523884) (lf 1523884)) (node (lf 1044953874766045382) (lf 9298140915524447191126) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1990887) (lf 9224281848650087874586) (lf 1990887) (lf 1990887)) (lf 3440943))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443187381) (lf 8043618171436002656284) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 1157533966891794468) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 1044946177512521798) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429659271) (lf 878288799225069596) (lf 14429659271) (lf 14429659271)) (node (lf 12685107381) (lf 7822203205952626606120) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 7231763265011608305676) (lf 8120901657) (lf 8120901657)) (lf 2056315)) (node (node (lf 1319065) (lf 5756068777307456864272) (lf 1319065) (lf 1319065)) (node (lf 46734412128261) (lf 8043618185729653817398) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 9224119712466432475150) (lf 8523604059) (lf 8523604059)) (lf 3482023)) (node (node (lf 11879686285) (lf 6420241640352802766872) (lf 11879686285) (lf 11879686285)) (node (lf 120410416455883) (lf 725157614727577612) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257863) (lf 7305793448880598712356) (lf 15638257863) (lf 15638257863)) (lf 3522881)))) (node (node (node (node (lf 106501) (lf 3342667) (lf 106501) (lf 106501)) (node (lf 3288719405) (lf 9371765728147973521432) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 1125988426924900364) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255266891) (lf 1099005863434027044) (lf 8255266891) (lf 8255266891))) (node (node (lf 9961593097067841052682) (lf 3375485) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655833) (lf 7379454321087469649950) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 127554489204769) (lf 1744981) (lf 1744981)) (lf 136905641074869)) (node (node (lf 50031738724379) (lf 927836086473351212) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 9371864816135868874792) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 7231871351402665394188) (lf 50033349713947) (lf 50033349713947)) (lf 1144052860663513274)) (node (node (lf 1324083581899038754) (lf 7379454313390888255504) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468216364308684866) (lf 8855419042361449857082) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778321) (lf 7748371185964799000602) (lf 778321) (lf 778321)) (lf 3424537))) (node (node (node (lf 1630343) (lf 3342675) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 7379409283991684235292) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720590862) (lf 141302814588942) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138553767592108) (lf 9224263840848648126502) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 3288473615) (lf 684626310546522128) (lf 3288473615) (lf 3288473615)) (node (lf 16711622825) (lf 9150422816960100646942) (lf 16711622825) (lf 16711622825)) (node (lf 14832804037) (lf 1157559257807093828) (lf 14832804037) (lf 14832804037)) (lf 1684415537855774774)) (node (node (lf 51129237069837) (lf 918836583665786938) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 7527172396562072010796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 1044950571666784268) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2089087)) (node (node (lf 128104984289445) (lf 8043681215233716191248) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101460473106039095364) (lf 9372062994310682837068) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1810593) (lf 1044942876024799258) (lf 1810593) (lf 1810593)) (lf 3162407))) (node (node (node (lf 1812045835) (lf 3162467) (lf 1812045835) (lf 1812045835)) (node (lf 1387172460931514421) (lf 9297933718055750565916) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436465225) (lf 141302814687258) (lf 5436465225) (lf 5436465225)) (node (lf 1657395039200477232) (lf 7453376426261984362564) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14295474309) (lf 927820693310300176) (lf 14295474309) (lf 14295474309)) (node (lf 16845856923) (lf 9372026940224896368670) (lf 16845856923) (lf 16845856923)) (node (lf 14967038151) (lf 141302815146066) (lf 14967038151) (lf 14967038151)) (lf 113643749955258445950812216)) (node (node (lf 10551960982613844549646) (lf 1135024762163740707) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9445588753034933305504) (lf 9371765743541136310324) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 7748371179367729233934) (lf 14832853197) (lf 14832853197)) (lf 3162371)) (node (node (lf 1351112876781576204) (lf 8043492068447412797464) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829174317131) (lf 9372081014206750490710) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908965) (lf 1126027460527210522) (lf 1908965) (lf 1908965)) (lf 3506485))) (node (node (node (lf 81000834017453136196747268) (lf 3195253) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 9371783744745506291740) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 945846092506480676) (lf 14027399313) (lf 14027399313)) (node (lf 2056435) (lf 1108013064970485830) (lf 2056435) (lf 2056435))) (node (node (lf 14429905031) (lf 927827290380328988) (lf 14429905031) (lf 14429905031)) (node (lf 12685058221) (lf 7527082322370501181480) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 6051225687487578062860) (lf 14564384921) (lf 14564384921)) (lf 68727732002907)) (node (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 9371927874227233570870) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376054815) (lf 7453376396575170412558) (lf 6376054815) (lf 6376054815)) (lf 3178761)) (node (node (lf 11142112670088899641358) (lf 7600833261072361553944) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119860593516738) (lf 1157515273583230988) (lf 119860593516738) (lf 119860593516738)) (node (lf 1892519) (lf 9076680879959936892964) (lf 1892519) (lf 1892519)) (lf 3227973)))) (node (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 7600959361861928157208) (lf 3288703017) (lf 3288703017)) (node (lf 121509793800333) (lf 747686058359308302) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175112365) (lf 9224480012531250675748) (lf 16175112365) (lf 16175112365))) (node (node (lf 96216999387271) (lf 3473789) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639541) (lf 6862972508620426952734) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 1157560355305472038) (lf 64327672045637) (lf 64327672045637)) (lf 9298276040563618513108)) (node (node (lf 10404369013426366930954) (lf 927837185984806947) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819292335) (lf 9371873823335123632168) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 1044926382410612748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701)) (node (node (lf 96218610196615) (lf 9297915697060171284496) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486189767) (lf 9372062984415078187066) (lf 127007486189767) (lf 127007486189767)) (node (lf 729169) (lf 9224110711864247484442) (lf 729169) (lf 729169)) (lf 3391773))) (node (node (node (lf 4899086341) (lf 3473751) (lf 4899086341) (lf 4899086341)) (node (lf 16308953269) (lf 8043492070646436053020) (lf 16308953269) (lf 16308953269)) (node (lf 14027448519) (lf 1125988427059118094) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 9076707902657212792870) (lf 17114734799) (lf 17114734799))) (node (node (lf 82209907429036952849072140) (lf 711647910458277904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232283) (lf 7896107270340352737310) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426915254343) (lf 1157540566243360838) (lf 65426915254343) (lf 65426915254343)) (lf 140204444672215)) (node (node (lf 10478164998020239958028) (lf 981891933633462330) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564833) (lf 8043708252224643252268) (lf 1564833) (lf 1564833)) (node (lf 9224371956382669815962) (lf 1126027459587686412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17114816759)) (node (node (lf 1044931881915957412) (lf 9371900831738748370960) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035271) (lf 9372026966613175435342) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 1044943975536443418) (lf 2105553) (lf 2105553)) (lf 3326247))) (node (node (node (lf 5033385995) (lf 3309923) (lf 5033385995) (lf 5033385995)) (node (lf 16443187381) (lf 8043591149838238384156) (lf 16443187381) (lf 16443187381)) (node (lf 5436448785) (lf 1157562553523453978) (lf 5436448785) (lf 5436448785)) (node (lf 1974481) (lf 7748542345840383574084) (lf 1974481) (lf 1974481))) (node (node (lf 116558702772356) (lf 963849490866397200) (lf 116558702772356) (lf 116558702772356)) (node (lf 4094124061) (lf 7527046293573482151976) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 135255500791926) (lf 5973401673) (lf 5973401673)) (lf 136905775554745)) (node (node (lf 8191210140627843104910) (lf 1117012567442522202) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 614467) (lf 7822320306140008218676) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 9224110705267177717774) (lf 16980353237) (lf 16980353237)) (lf 3252619)) (node (node (lf 1450157) (lf 6715371531134182948888) (lf 1450157) (lf 1450157)) (node (lf 58829040082955) (lf 9372063014101892137072) (lf 58829040082955) (lf 58829040082955)) (node (lf 2007269) (lf 7231871364596804927524) (lf 2007269) (lf 2007269)) (lf 3522871))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577405111) (lf 8043699236229295472668) (lf 16577405111) (lf 16577405111)) (node (lf 12470404365078758056002) (lf 1098968479837356068) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 68727597867061) (lf 1108013065238921290) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959230598) (lf 783713199668355102) (lf 117659959230598) (lf 117659959230598)) (node (lf 16980091053) (lf 7527091329569755938856) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 7453178237092054122508) (lf 16711885001) (lf 16711885001)) (lf 69827243630651)) (node (node (lf 10773096719422698307588) (lf 8043465042451602014224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713432342661) (lf 8043681238323460374586) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 1044946173754425358) (lf 14967070935) (lf 14967070935)) (lf 3178765)) (node (node (lf 11879702695) (lf 6715398552731947221016) (lf 11879702695) (lf 11879702695)) (node (lf 51132458639373) (lf 1157532865769537548) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608430249) (lf 1044943976207532068) (lf 128108608430249) (lf 128108608430249)) (lf 3162439))))) (node (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 11745419407) (lf 7822203197156533583896) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082885) (lf 1157540562351046668) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 9002920925262728740900) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499303) (lf 9150566931048665137180) (lf 1499303) (lf 1499303)) (node (lf 133605092925651) (lf 1157533967026012198) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407238955171892) (lf 1126034062831468660) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1777817) (lf 927828389891694622) (lf 1777817) (lf 1777817)) (node (lf 8523341883) (lf 7600959370658021179432) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 7231862344203410636812) (lf 67626206978123) (lf 67626206978123)) (lf 140204713140467)) (node (node (lf 810742502202318980) (lf 8043483056850111528976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412634141899923931268) (lf 8855364999165921312826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 1108013061212389390) (lf 17114587351) (lf 17114587351)) (lf 3244303))) (node (node (node (lf 1351813) (lf 3490127) (lf 1351813) (lf 1351813)) (node (lf 7583703057) (lf 9372026936926361485336) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139599) (lf 891801246435426318) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980418733) (lf 9002893904764476096550) (lf 16980418733) (lf 16980418733))) (node (node (lf 783713206245908614) (lf 3473791) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416639145) (lf 8043600158137004769310) (lf 12416639145) (lf 12416639145)) (node (lf 14564368595) (lf 891820487016497220) (lf 14564368595) (lf 14564368595)) (lf 2023543)) (node (node (lf 120409073901723) (lf 900818886352986164) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 9371909852132142661672) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 7453367388276404027404) (lf 138003676356819) (lf 138003676356819)) (lf 14020102025499227422780)) (node (node (lf 1035927981531652230) (lf 9371765723749927010320) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 9371909869724328706120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827033) (lf 1044926383350136858) (lf 1827033) (lf 1827033)) (lf 3408159))) (node (node (node (lf 4899151889) (lf 3375457) (lf 4899151889) (lf 4899151889)) (node (lf 16241836212) (lf 6862945485923151052828) (lf 16241836212) (lf 16241836212)) (node (lf 13893197967) (lf 891801247240732698) (lf 13893197967) (lf 13893197967)) (node (lf 15503843503) (lf 9224317884044176670758) (lf 15503843503) (lf 15503843503))) (node (node (lf 10537345157) (lf 810727101253836816) (lf 10537345157) (lf 10537345157)) (node (lf 16845873339) (lf 8043735266125826129950) (lf 16845873339) (lf 16845873339)) (node (lf 14564384979) (lf 1157562556476244038) (lf 14564384979) (lf 14564384979)) (lf 9372063017957968363702)) (node (node (lf 8117414157133615939724) (lf 981896882039767116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 8043618181331607306286) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 7748326143371455447054) (lf 6241820749) (lf 6241820749)) (lf 1056893)) (node (node (lf 12483674284) (lf 5829873772398985314328) (lf 12483674284) (lf 12483674284)) (node (lf 972891882211819716) (lf 9372026969911710318676) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1892581) (lf 1044946174559731738) (lf 1892581) (lf 1892581)) (lf 3522861))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 7527109337371195686940) (lf 16443154597) (lf 16443154597)) (node (lf 14027448521) (lf 882795697723179044) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1108013064836268100) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282224793) (lf 927825091357073432) (lf 12282224793) (lf 12282224793)) (node (lf 4094009373) (lf 7379481348182792060968) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 5682236762817187397644) (lf 5973385241) (lf 5973385241)) (lf 9445854497302812229816)) (node (node (lf 270353) (lf 1144052852273938467) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 9372026952319524274228) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1044926382544830478) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 1548461) (lf 7895963151853741735960) (lf 1548461) (lf 1548461)) (node (lf 99740291179273090748661770) (lf 17248878625) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 9002758795676143108132) (lf 15369543845) (lf 15369543845)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 1433743) (lf 7600869289869380583448) (lf 1433743) (lf 1433743)) (node (lf 13758980293) (lf 1157559254048997388) (lf 13758980293) (lf 13758980293)) (node (lf 9150634525732254580904) (lf 9002956954059747770404) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 9372062967922403770396) (lf 1515577) (lf 1515577)) (node (lf 1089988771796639938) (lf 945847192018108454) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 134706483601589)) (node (node (lf 32437673631771) (lf 981871586225446942) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 7822338313941447966760) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 1044925282898968588) (lf 52232909840411) (lf 52232909840411)) (lf 140204578857147)) (node (node (lf 1026919682631049348) (lf 7895918111459421437968) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47834058006599) (lf 8043744288718243676218) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 7231862351899992031258) (lf 17114587295) (lf 17114587295)) (lf 3490065))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 6346391615862070296604) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623686) (lf 945833995731091470) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 138554573095084) (lf 7748524314949199642662) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 927837191354310790) (lf 107212852977692) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416622745) (lf 7822257243650597011486) (lf 12416622745) (lf 12416622745)) (node (lf 16443416787) (lf 127556503478340) (lf 16443416787) (lf 16443416787)) (lf 69826975031351)) (node (node (lf 119859250954395) (lf 1144014369366392867) (lf 119859250954395) (lf 119859250954395)) (node (lf 499769) (lf 9372080988917983051816) (lf 499769) (lf 499769)) (node (lf 120410684874907) (lf 9224263826554996965388) (lf 120410684874907) (lf 120410684874907)) (lf 16980549853)) (node (node (lf 97318121824421) (lf 7600959357463881646096) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 9372062992111659581512) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 7305793443383040573466) (lf 1810649) (lf 1810649)) (lf 3260709))) (node (node (node (lf 1188989886728896516) (lf 3490145) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 64325255864357) (lf 6862963500321660567580) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 945844442769276954) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131956832059566) (lf 9076897053841562697766) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14295441541) (lf 900799095143686160) (lf 14295441541) (lf 14295441541)) (node (lf 1532059) (lf 9150566932148176764958) (lf 1532059) (lf 1532059)) (node (lf 135804116164807) (lf 1107996567665557578) (lf 135804116164807) (lf 135804116164807)) (lf 9372058511608756486326)) (node (node (lf 52231030431771) (lf 981897974504865827) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 9371846805035894243374) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 7231862345302922264590) (lf 6241755165) (lf 6241755165)) (lf 2105597)) (node (node (lf 1523886) (lf 8043483061248158040088) (lf 1523886) (lf 1523886)) (node (lf 1044953874766045380) (lf 9371927891819419615318) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1892547) (lf 1044950572606308378) (lf 1892547) (lf 1892547)) (lf 3457327))) (node (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685058213) (lf 8855274910680699322396) (lf 12685058213) (lf 12685058213)) (node (lf 16174948557) (lf 909817289648668705) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 1044950575559098438) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905049) (lf 783712101566103580) (lf 14429905049) (lf 14429905049)) (node (lf 12685107373) (lf 7895990182247599030312) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 7305550241306580729868) (lf 14564384981) (lf 14564384981)) (lf 69827377979499)) (node (node (lf 1319057) (lf 5829855753602429288464) (lf 1319057) (lf 1319057)) (node (lf 11953868503918762827842) (lf 9371846809433940754486) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376087583) (lf 7305793436785970806798) (lf 6376087583) (lf 6376087583)) (lf 3514795)) (node (node (lf 12684992677) (lf 6641602569237720039448) (lf 12684992677) (lf 12684992677)) (node (lf 981897982156300482) (lf 1157503178955145228) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15638257831) (lf 7453367401470543560740) (lf 15638257831) (lf 15638257831)) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3375437) (lf 303109) (lf 303109)) (node (lf 3288719401) (lf 7600896311467144855576) (lf 3288719401) (lf 3288719401)) (node (lf 13758980237) (lf 725164211931660302) (lf 13758980237) (lf 13758980237)) (node (lf 199019792785482) (lf 1108013062688784420) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 9961593105863934074890) (lf 3391869) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639543) (lf 8043537107742221467678) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369477) (lf 127554490212390) (lf 48933972369477) (lf 48933972369477)) (lf 139104664461525)) (node (node (lf 32437673615371) (lf 981879282806915107) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325103) (lf 7822347321140702724136) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 7305658327697637818380) (lf 67626072694811) (lf 67626072694811)) (lf 1144052860663316666)) (node (node (lf 1324087979945549858) (lf 7527028265980833103888) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468220762355195970) (lf 9150566947541339553850) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 761945) (lf 1044925283838492698) (lf 761945) (lf 761945)) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 1098966829294845966) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734823) (lf 7748542329347709157414) (lf 17114734823) (lf 17114734823))) (node (node (lf 5435957263) (lf 702640709056036880) (lf 5435957263) (lf 5435957263)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 1107993268392067105) (lf 16443416773) (lf 16443416773)) (lf 140204444672243)) (node (node (lf 10478020867438799962124) (lf 963872580610506787) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564861) (lf 7600959372857044434988) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 9224317869750525509644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 115457138711704186634616894)) (node (node (lf 128105521160357) (lf 9371846788543219826704) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 9372081008709192351820) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 9224254827052323602458) (lf 1777873) (lf 1777873)) (lf 3211559))) (node (node (node (lf 5033271307) (lf 3195235) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950966136868) (lf 6862972507520915324956) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 1098966830100152346) (lf 7583965263) (lf 7583965263)) (node (lf 1657395039200477232) (lf 7748524331441874059332) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14295670941) (lf 927820693310562320) (lf 14295670941) (lf 14295670941)) (node (lf 1548349) (lf 9372062969021915398174) (lf 1548349) (lf 1548349)) (node (lf 16577650887) (lf 1126015366369067090) (lf 16577650887) (lf 16577650887)) (lf 13872528070710259286072)) (node (node (lf 10671579279) (lf 1144031961552699427) (lf 10671579279) (lf 10671579279)) (node (lf 1597507) (lf 8043618184630142189620) (lf 1597507) (lf 1597507)) (node (lf 16980353243) (lf 1044925283033186318) (lf 16980353243) (lf 16980353243)) (lf 3187075)) (node (node (lf 11068316686594672459788) (lf 6346436649659320827928) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 43435877294091) (lf 9372026973210245202010) (lf 43435877294091) (lf 43435877294091)) (node (lf 16443580645) (lf 9076897047244492931098) (lf 16443580645) (lf 16443580645)) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3277173) (lf 95118293082253) (lf 95118293082253)) (node (lf 1396149973103861798) (lf 7527172387765978988572) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948497) (lf 127554354970657) (lf 16174948497) (lf 16174948497)) (node (lf 1990867) (lf 1126027463480000582) (lf 1990867) (lf 1990867))) (node (node (lf 100066162573446) (lf 981870486713819164) (lf 100066162573446) (lf 100066162573446)) (node (lf 12685058205) (lf 7600869298665473605672) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 6125012663782550487052) (lf 14564368585) (lf 14564368585)) (lf 68727732002875)) (node (node (lf 29140078370853) (lf 6862873421732043227152) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868503918561476612) (lf 9372026953419035902006) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8523604047) (lf 1044943974731137038) (lf 8523604047) (lf 8523604047)) (lf 3211529)) (node (node (lf 1360121175547961382) (lf 7822194189957278826520) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1679437) (lf 747686058225090572) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 9224254832549881741348) (lf 16577781959) (lf 16577781959)) (lf 3260741)))) (node (node (node (node (lf 4630814725) (lf 3359055) (lf 4630814725) (lf 4630814725)) (node (lf 3288702993) (lf 7822320290746845429784) (lf 3288702993) (lf 3288702993)) (node (lf 13758931085) (lf 747675612126429198) (lf 13758931085) (lf 13758931085)) (node (lf 16980517069) (lf 7305793449980110340134) (lf 16980517069) (lf 16980517069))) (node (node (lf 113809185431687) (lf 3506557) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825541145) (lf 7379481342685233922078) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429731908) (lf 1125991177113255974) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9298276040563618513076)) (node (node (lf 10404369013426501148682) (lf 927837185984978990) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819292319) (lf 7896161319033439420456) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 9002758782482003574796) (lf 121510733439179) (lf 121510733439179)) (lf 68727732084829)) (node (node (lf 819750800968704134) (lf 9371702673355143708688) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113812943986823) (lf 9372080998813587701818) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056857) (lf 7231871359099246788634) (lf 1056857) (lf 1056857)) (lf 3473693))) (node (node (node (lf 2751668229) (lf 3539287) (lf 2751668229) (lf 2751668229)) (node (lf 16308986037) (lf 8855148809891132719132) (lf 16308986037) (lf 16308986037)) (node (lf 13893198023) (lf 738678859909857306) (lf 13893198023) (lf 13893198023)) (node (lf 17114734767) (lf 9224281855247157641254) (lf 17114734767) (lf 17114734767))) (node (node (lf 792721505079378060) (lf 756683904920084496) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 67624193450011) (lf 8043681222930297585694) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641470535) (lf 127556637696070) (lf 52232641470535) (lf 52232641470535)) (lf 140204444672183)) (node (node (lf 10537361549) (lf 927851479636181059) (lf 10537361549) (lf 10537361549)) (node (lf 2105535) (lf 9372026947921477763116) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 6051225688587089690638) (lf 6241869909) (lf 6241869909)) (lf 17114816703)) (node (node (lf 1044936279962468516) (lf 9371909838938003128336) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 9372062995410194464846) (lf 128107668906183) (lf 128107668906183)) (node (lf 1712289) (lf 9002902905366661087258) (lf 1712289) (lf 1712289)) (lf 3424553))) (node (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 6863008536317934354460) (lf 12685058213) (lf 12685058213)) (node (lf 7583965257) (lf 747687700647411745) (lf 7583965257) (lf 7583965257)) (node (lf 1974449) (lf 1044946177378304068) (lf 1974449) (lf 1974449))) (node (node (lf 116560313417880) (lf 981863889644052496) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107771) (lf 7600833269868454576168) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 141303754850422) (lf 8120901719) (lf 8120901719)) (lf 136905775456473)) (node (node (lf 1318945) (lf 1135026961187029027) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 9371846808334429126708) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 7231871352502177021966) (lf 14832803997) (lf 14832803997)) (lf 3260675)) (node (node (lf 12684992677) (lf 7379454317788934766616) (lf 12684992677) (lf 12684992677)) (node (lf 58829979639883) (lf 9372081028500401651824) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876165) (lf 7305658340891777351716) (lf 1876165) (lf 1876165)) (lf 3391803))) (node (node (node (lf 774704907479523460) (lf 3277175) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416639143) (lf 8043708243428550230044) (lf 12416639143) (lf 12416639143)) (node (lf 1522263958689046594) (lf 1107975679092113444) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528305913909) (lf 1126027463748436042) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117659959279750) (lf 783713201077731358) (lf 117659959279750) (lf 117659959279750)) (node (lf 16980091037) (lf 7822239234749645635624) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 7748326142271943819276) (lf 14564270233) (lf 14564270233)) (lf 69827243499579)) (node (node (lf 10773132748219717271556) (lf 5829873768000938803216) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125908377247941) (lf 9298059835337991585850) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070927) (lf 9076707889463073259534) (lf 14967070927) (lf 14967070927)) (lf 3244301)) (node (node (lf 11879702671) (lf 6862972505321892069400) (lf 11879702671) (lf 11879702671)) (node (lf 12249052440094493458500) (lf 891801246301208588) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 128108474212521) (lf 9002902910864219226148) (lf 128108474212521) (lf 128108474212521)) (lf 3211591))))) (node (node (node (node (node (lf 1161964990027087876) (lf 3424585) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 1433767) (lf 9371729699350954491928) (lf 1433767) (lf 1433767)) (node (lf 14027432139) (lf 127554154496012) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063176) (lf 9076707901557701165092) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 2023607) (lf 9298140883638609985564) (lf 2023607) (lf 2023607)) (node (lf 133605361361107) (lf 909818389160312865) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 1126035162343096438) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14564139161) (lf 927828389891956766) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 7822320299542938452008) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 7305649320498383061004) (lf 67626206978075) (lf 67626206978075)) (lf 140204713140411)) (node (node (lf 1026919682631073957) (lf 6198817656675055681552) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412670170696942895236) (lf 9150512904345811009594) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038111) (lf 1126027459721904142) (lf 14967038111) (lf 14967038111)) (lf 3326223))) (node (node (node (lf 1613957) (lf 3539279) (lf 1613957) (lf 1613957)) (node (lf 11879702701) (lf 9372062965723380514840) (lf 11879702701) (lf 11879702701)) (node (lf 43435743043599) (lf 1157533965415399438) (lf 43435743043599) (lf 43435743043599)) (node (lf 15369609389) (lf 9076680881059448520742) (lf 15369609389) (lf 15369609389))) (node (node (lf 927828394321764486) (lf 3506559) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416639129) (lf 7379535385880762466334) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 1157533969039278148) (lf 121510330785989) (lf 121510330785989)) (lf 69827109511255)) (node (node (lf 102265185861787) (lf 963869282075574307) (lf 102265185861787) (lf 102265185861787)) (node (lf 516157) (lf 9150566937645734903848) (lf 516157) (lf 516157)) (node (lf 122610245066907) (lf 1044942875085275148) (lf 122610245066907) (lf 122610245066907)) (lf 14020102025498824769596)) (node (node (lf 1384489) (lf 7600896307069098344464) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9298140907827865796680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827025) (lf 9002758790178584969242) (lf 1827025) (lf 1827025)) (lf 3490079))) (node (node (node (lf 4899282961) (lf 3408225) (lf 4899282961) (lf 4899282961)) (node (lf 16241868980) (lf 7527028272577902870556) (lf 16241868980) (lf 16241868980)) (node (lf 14966972615) (lf 1157533966220705818) (lf 14966972615) (lf 14966972615)) (node (lf 17114456239) (lf 1099005863568244774) (lf 17114456239) (lf 17114456239))) (node (node (lf 12147990681) (lf 837748699420712976) (lf 12147990681) (lf 12147990681)) (node (lf 1564859) (lf 9371900839435329765406) (lf 1564859) (lf 1564859)) (node (lf 14564384967) (lf 1157540566511796298) (lf 14564384967) (lf 14564384967)) (lf 9372063017957968232630)) (node (node (lf 1302559) (lf 1144026463994478627) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 7527172397661583638574) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 1044919785474965518) (lf 8389369941) (lf 8389369941)) (lf 1056889)) (node (node (lf 12483674284) (lf 6198808653873847435288) (lf 12483674284) (lf 12483674284)) (node (lf 1044949476249747652) (lf 9372062998708729348180) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1990885) (lf 9002920919765170602010) (lf 1990885) (lf 1990885)) (lf 3359023))) (node (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 2007221) (lf 7600896313666168111132) (lf 2007221) (lf 2007221)) (node (lf 16174948559) (lf 882795695575695396) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1126027463345782852) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429708441) (lf 981868287690563608) (lf 14429708441) (lf 14429708441)) (node (lf 8389107757) (lf 7527055300772736909352) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 6051171644292049518604) (lf 8120901705) (lf 8120901705)) (lf 9445854497302006923448)) (node (node (lf 1319071) (lf 1144052852273938499) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 9002758783581515202574) (lf 6376087639) (lf 6376087639)) (lf 3416479)) (node (node (lf 1417357) (lf 8043537104443686584344) (lf 1417357) (lf 1417357)) (node (lf 99740291233316286277107722) (lf 141303619682337) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1908967) (lf 9076545771971115532324) (lf 1908967) (lf 1908967)) (lf 3473729)))) (node (node (node (node (lf 13020217476) (lf 3260747) (lf 13020217476) (lf 13020217476)) (node (lf 11745419407) (lf 7822230218754297856024) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 1107974028415385612) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 9076743930354720194596) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863667727) (lf 3244411) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 9372080982320913285148) (lf 3825655861) (lf 3825655861)) (node (lf 1089990970819895490) (lf 945847189870624806) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 139104933028053)) (node (node (lf 50029859676187) (lf 981891931754414110) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 7896125290236420390952) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 9076536751577721241612) (lf 67626341195803) (lf 67626341195803)) (lf 140204578660539)) (node (node (lf 1368103) (lf 8043492064049366286352) (lf 1368103) (lf 1368103)) (node (lf 12027664488512367419458) (lf 9298122885732774887482) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778333) (lf 7305649328194964455450) (lf 778333) (lf 778333)) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 11879686313) (lf 6420178592157042720796) (lf 11879686313) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 1157540562485264398) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131956697825452) (lf 1044943976341749798) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1140973581) (lf 112163272884259) (lf 1140973581) (lf 1140973581)) (node (lf 16711622837) (lf 8043618172535514284062) (lf 16711622837) (lf 16711622837)) (node (lf 14564368581) (lf 127556503216196) (lf 14564368581) (lf 14564368581)) (lf 1684415537923154006)) (node (node (lf 119859250970779) (lf 1144014369366499382) (lf 119859250970779) (lf 119859250970779)) (node (lf 466993) (lf 7379508371979579588652) (lf 466993) (lf 466993)) (node (lf 138003407790235) (lf 7748542315054057996300) (lf 138003407790235) (lf 138003407790235)) (lf 16980353213)) (node (node (lf 101716168335525) (lf 7822320286348798918672) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528773) (lf 9372081006510169096264) (lf 4899528773) (lf 4899528773)) (node (lf 1810641) (lf 7453367395972985421850) (lf 1810641) (lf 1810641)) (lf 3309861))) (node (node (node (lf 1188989886728962052) (lf 3514795) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 64325524299813) (lf 7379472334386467536924) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 1157540563290570778) (lf 1712209) (lf 1712209)) (node (lf 139654084542638) (lf 9224471006431507546150) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 14295670937) (lf 918813493921341456) (lf 14295670937) (lf 14295670937)) (node (lf 2056379) (lf 9298140884738121613342) (lf 2056379) (lf 2056379)) (node (lf 14430134471) (lf 1157562556744679498) (lf 14430134471) (lf 14430134471)) (lf 2039929)) (node (node (lf 10551960982613844549658) (lf 1117005965339246659) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105521) (lf 9371873826633658515502) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 7305649321597894688782) (lf 8389369885) (lf 8389369885)) (lf 2105593)) (node (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9372026971011221946454) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 9224317877447106904090) (lf 1990851) (lf 1990851)) (lf 3506479))) (node (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16443220149) (lf 9150422815860589019164) (lf 16443220149) (lf 16443220149)) (node (lf 14027432081) (lf 909817295487451172) (lf 14027432081) (lf 14027432081)) (node (lf 2023667) (lf 9224317901636362715206) (lf 2023667) (lf 2023667))) (node (node (lf 14429708423) (lf 837755297094647836) (lf 14429708423) (lf 14429708423)) (node (lf 12685107357) (lf 9371729708147047514152) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 7453124193896525578252) (lf 14564384969) (lf 14564384969)) (lf 69827377979483)) (node (node (lf 303139) (lf 6198790635077291409424) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 9371900852629469298742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 1044942875219492878) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 11611185293) (lf 7379472332187444281368) (lf 11611185293) (lf 11611185293)) (node (lf 113263389532354) (lf 725164211797442572) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023655) (lf 7748515306650433257508) (lf 2023655) (lf 2023655)) (lf 3178821)))) (node (node (node (node (lf 565253) (lf 3391821) (lf 565253) (lf 565253)) (node (lf 3288719377) (lf 8043618169236979400728) (lf 3288719377) (lf 3288719377)) (node (lf 14027432133) (lf 738678859104550926) (lf 14027432133) (lf 14027432133)) (node (lf 16980517093) (lf 1126027461198299172) (lf 16980517093) (lf 16980517093))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639465) (lf 6862963501421172195358) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 141302814785574) (lf 51132995625029) (lf 51132995625029)) (lf 139104664330421)) (node (node (lf 50029859659787) (lf 900815587818102830) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325087) (lf 7896134297435675148328) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 7453232280287582666764) (lf 67626072629275) (lf 67626072629275)) (lf 1135045111048782010)) (node (node (lf 1324087980348203042) (lf 7600815242275805528080) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762757849154) (lf 9298140900131284402234) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761937) (lf 9002749782979330211866) (lf 761937) (lf 761937)) (lf 3244315))) (node (node (node (lf 1677860869) (lf 3424597) (lf 1677860869) (lf 1677860869)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 1157559254183215118) (lf 14027448523) (lf 14027448523)) (node (lf 16175128783) (lf 1044946175365038118) (lf 16175128783) (lf 16175128783))) (node (node (lf 3288473613) (lf 702640711203520528) (lf 3288473613) (lf 3288473613)) (node (lf 9150418326558640242840) (lf 9371783745845017919518) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9003002018649834406084) (lf 1126007669787672644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775538359)) (node (node (lf 10478164982626875817996) (lf 981886979388424227) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564857) (lf 7822320301741961707564) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 1099005861823414284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093889002893577273406)) (node (node (lf 828759099802173604) (lf 8043708236831480463376) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 119310502125765) (lf 9298140911126400680014) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 7453376403172240179226) (lf 2105561) (lf 2105561)) (lf 3260711))) (node (node (node (lf 1812062219) (lf 3228003) (lf 1812062219) (lf 1812062219)) (node (lf 12416622757) (lf 8043564128240474112028) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 1107974029354909722) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200477232) (lf 1044943978355015748) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14295670917) (lf 954842291477438480) (lf 14295670917) (lf 14295670917)) (node (lf 4094124085) (lf 9372080983420424912926) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 1157562557281550418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872528070710125068344)) (node (node (lf 12819095695) (lf 1080983764853276707) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 7527172400960118521908) (lf 565315) (lf 565315)) (node (lf 14832853149) (lf 9002749776382260445198) (lf 14832853149) (lf 14832853149)) (lf 3195139)) (node (node (lf 11879686309) (lf 6420223625954293252120) (lf 11879686309) (lf 11879686309)) (node (lf 58829979623499) (lf 9372063002007264231514) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638241477) (lf 9224470999834437779482) (lf 15638241477) (lf 15638241477)) (lf 3424567))) (node (node (node (lf 112710479126669) (lf 3309941) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639143) (lf 8043681221830785957916) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 127554355994660) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1044950575827533898) (lf 2007157) (lf 2007157))) (node (node (lf 117658348617862) (lf 981870486714081308) (lf 117658348617862) (lf 117658348617862)) (node (lf 16980091061) (lf 7822230227550390878248) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 7231817308207136849932) (lf 16711885013) (lf 16711885013)) (lf 68727731871803)) (node (node (lf 88253503491431971867082756) (lf 7379382255796850196496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 9372062982216054931510) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 9224263827654508593166) (lf 6375989279) (lf 6375989279)) (lf 3293449)) (node (node (lf 1360113478899384334) (lf 9371720692151699734552) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 42336231399437) (lf 1157516373094875148) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 7453376408669798318116) (lf 16577781927) (lf 16577781927)) (lf 3293509)))) (node (node (node (node (lf 1155205) (lf 3408207) (lf 1155205) (lf 1155205)) (node (lf 7583703085) (lf 9371846792941266337816) (lf 7583703085) (lf 7583703085)) (node (lf 14832738445) (lf 1157516373229092878) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 7453367402570055188518) (lf 16980517037) (lf 16980517037))) (node (node (lf 113810124955783) (lf 3539325) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639529) (lf 8043564129339985739806) (lf 8120639529) (lf 8120639529)) (node (lf 12544308438262711230546) (lf 1157562554328760358) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9298276040563618382004)) (node (node (lf 102815008792731) (lf 963865983540813870) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 8043735271623384268840) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 9076545758776975998988) (lf 138003542139091) (lf 138003542139091)) (lf 14020102025499227619420)) (node (node (lf 1035927981531660455) (lf 7379472327789397770256) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023060679) (lf 9371864833728054919240) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056849) (lf 7305658335394219212826) (lf 1056849) (lf 1056849)) (lf 3490077))) (node (node (node (lf 4899151877) (lf 3391835) (lf 4899151877) (lf 4899151877)) (node (lf 16308986039) (lf 9150296715071022415900) (lf 16308986039) (lf 16308986039)) (node (lf 113813078204559) (lf 747686059164614682) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174932143) (lf 1044950573411614758) (lf 16174932143) (lf 16174932143))) (node (node (lf 7674638256168252850316) (lf 756683906732064784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1414164371881811994) (lf 9371846796239801221150) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65426781003847) (lf 141302815047750) (lf 65426781003847) (lf 65426781003847)) (lf 136905775440055)) (node (node (lf 12684861595) (lf 1144024264971190339) (lf 12684861595) (lf 12684861595)) (node (lf 1548473) (lf 9372062976718496792620) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 6125012664882062114830) (lf 6241869901) (lf 6241869901)) (lf 9445881521099733975230)) (node (node (lf 1044936280432255142) (lf 9372026932528314974224) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035269) (lf 9372081009808703979598) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445732885817342951584) (lf 9076689881661633511450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391789))) (node (node (node (lf 24740152582155) (lf 3359083) (lf 24740152582155) (lf 24740152582155)) (node (lf 1548469) (lf 8043600157037493141532) (lf 1548469) (lf 1548469)) (node (lf 5436416017) (lf 747687708901818404) (lf 5436416017) (lf 5436416017)) (node (lf 16175145169) (lf 1044950575424880708) (lf 16175145169) (lf 16175145169))) (node (node (lf 116560313385092) (lf 981863889644314640) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094074925) (lf 7822194198753371848744) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 141304023285882) (lf 5973401625) (lf 5973401625)) (lf 136905641238745)) (node (node (lf 270367) (lf 1144034160575987747) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 9371864822732938641460) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 7305658328797149446158) (lf 16980353229) (lf 16980353229)) (lf 3293443)) (node (node (lf 11611185293) (lf 7527028270378879615000) (lf 11611185293) (lf 11611185293)) (node (lf 58829174300683) (lf 9372081032898448162936) (lf 58829174300683) (lf 58829174300683)) (node (lf 1876133) (lf 7453232293481722200100) (lf 1876133) (lf 1876133)) (lf 3350935))) (node (node (node (lf 918820095555379332) (lf 3342711) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16577405111) (lf 8043735265026314502172) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157712302146) (lf 1125990077601628196) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 68727329169461) (lf 1099005866521034834) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1253401) (lf 837756396606275614) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 9371765736944066543656) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 1044919785340747788) (lf 16711884953) (lf 16711884953)) (lf 67627146502203)) (node (node (lf 10773132750418740527108) (lf 6198808649475800924176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 9371846811632964010042) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 1044950571801001998) (lf 17114587355) (lf 17114587355)) (lf 3293453)) (node (node (lf 1450159) (lf 7379481339386699038744) (lf 1450159) (lf 1450159)) (node (lf 100344237589254090412032012) (lf 1157533965281181708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 9224263839749136498724) (lf 136905372803273) (lf 136905372803273)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p27395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284c53081630a9e0ba477487670f36225409c8725021214cc5b98cc78a2a145c6634ee98e961d3c5bb82a102c61e4408049318e961d3c5bb875116ea1d345bc87410b760d441a7893114c205842a782e9125e1c9c1978895113a1d9c3b688670f3e195c09d846100ba030c4d249318ea21d34315862d0e961d3c5bb8b750e8224c436b88830ed221a424289a516e30894230865695ff0b8c393493185420a6c50980c716a524be174854f0dae1c9c440839f912e22520dcc74b0e9e2ddc0dc8aff053e11dc3a8874d0c5618b45bc8741093e2dbc774839f0dae19ec5a98485134a010c0678a12890b16ec1a8834f125d0e7e3a0874d0e962de43a78b7708ee06e457f829f093e2dbc3a8862b126216ec2db84dd09ce2dc45b6848506ee17441cf83c49dd31d2c3a88b7504461d34315862d0e8216ec1a8834f11061da4434865708c22694497c0790185127e33c84e30a8e1b5c24f8f4f110124b61ba87f91db205fa0dcc1b90cce3aba3fbc7af0f63210c3fb41b98e961d3c5bb81b90ea2069c3a6862b07ea18b40e7892d16f224c44978ee916a6060433a85d11f3e19e45b784ab1f4631e46588179003a1ec477b83749f471d343a8862d069617b47c14f9f8bce3362774c74b0e9e2ddc3a8874d16f219ec7748cd883731d2c49881b90bf619d42e841b98e9624c43a8874d0c5a18ac0dc874f16ee2de466c867b1f3e2d4a0dcc74f0e9a16ec2db86670d3617441bb85fb03720f0a7d0cec303813e7e3a8874d069e0d2c7af862c9f3b221444c41b98e9e1d341a7834b0ba21a742fc818103713e6e138869c9f330f340e08b6d00922bfa7cbc5c30fde222c4294f958f3e1db444e872685a319cc16882489f270d6c02c83e4905f001c41788630eb93e463a8874d0e9619242e587129f1f17c41d54ef1809a1ecc3b9c88b0ee51eee3dd8ef107293e36249848e9f17133c1d54f8980660eaa7c3c74b0b1216fa7c2c6010dd13e0e1178181036d294e7c182dd05b2294a7c1ca4d05ce29c27c0c74709ba159c2d043ab86c20eaa7b4c46b1ed13d5e7ab813a9eff1d2c3254f7d88ca003c365835f07893dee19e85a902b53de62eb83889eef0be40e54f758b42211c3b3881708053d462d08f5109413c4e2d08f13114221127b9c16905de0c4c1a94f719ec614ca7b7c5d903153da61bb83c49ebb0d7c232857d1ed23d742df83eb09ea0e227b6c19b036d3dae1bb855908413da62a8855307113d9e1f5844c9ecb1f8c1994f5d88ca3d742df4f63891612343388536957317741c34a9d957202340458a9c95732ae40448b489ec30d7c1c34f499e920cca7afc18103813d761db844c8d970d841ce800e8d8f1b1c2e586ca9eb719bc1234f598ede21427abc5a10f36225c4234ae395fe0c3c5714f538a7a3d4a3dfc8970f7d3d4e2b38f529e830bfc7a04f5582d2158403d81449ea7136423c85a1093a3d464238f4f912e20d2426c76d109a16827a6c5a50899206e427881a9e970a3c35683331e263d263f088a1914622827a3c3eb0a653d1670885131c113d0616b828f06663d041284f43837e00d41e5425584aa0ccc7a0c7d1112e1f8a794c0351e513cfe08e882d0f2f21ec3cb4f3d8bae0e1a79dc20303993ce633982489e6f18143744bf397e62fc41a94f358cd61742799c6650ba13cc62e985d09e5f0bcc11783529e5b0ddc1e64f2b84d206bc0c54f0b86be3c2a794c5f903493c9e13180d89e4b19cc2e84f23901a20b2790c1e103953c6e78d87fe9e3f17c42e84f1185d23c4278ec5ef0ba13c6e43d87849e330d8c1f94f178e7617bc3664f15859e07321d1c36107451ce63a185750e713c4e3a187389e231d142a7833302761f8c787c8970f353c3632a833310d621b43f34f0b8956123a447c87b111d3c260f3807c9e0f077c03e4f058cde1742781c8a310713c06451881c9dff3afc0c9485590aa170a77ec5151dcd1bb63768b99173b1bcc5ce46ed8df21bb45cb4ed78e9a1d2c76b4efb9dd60e4a401c84310051d663ac80068ecb1eec240876510653be63d487b29def1d943fc4761800e1d7e3b0875e9deb1d943dd4ef38f760e5c778c76510093bbe1ae8ee48f0722343c14eed86b205c43a8874f0c0e18241d681a70726064c775c80310861ee2774c5e70c0d3b9e1ae84bf1dcb0e5c2408ee38ffa2234415480d90f62032770c3751dbf1fbc3aa87538ea6001a76ec01d02fd3b6e00c817e9db31d943d84ed78ce60b3c3894ed58ea21d3475d4ed386c6008c207838888ff0d7423f4ed18bd217ac67084bf19813b3e75088289d871d443a68ec29d33001c74c817e9d9b00ac765c0d7001d20c6421883090b3170c23f88591d93218c4174ec7838618b2762c02503193b0e0f0862c9d830ee43034ebf8b861ed444688549d7b009c0074ebb881a18aa75cc02501c13ade012800e9d6b21642e147a991161ea23bdc88b0ef53ace01384ab01c13ac63a8874d0c553abe3a7874d095a1a6a756c3e71d57001c406887b0eb13aa600e817a8eb71d6c1f4481190862042753c75b07cd3a96017800e8eb71d6c4064ea39d2a202a750c88b0fdd3a7e1ad85c29d3b00ac0074e9b84ce1a7274cc7a911161d4a74bc8551d2b22343fe475b8eb63a4e42b85c29d2322343da4e8f8ea21d2c103864a9d1b0d641ad8cb89d1705c40cb4e898bee1b1223dc35d08f5) (q (ReplayFast.packedGroup 6 0xf0c249874b0e82189c0c1803101d603a40dc829504a611540638cbf196224bc1d78a7888ab1d3c3a6869f19b1094e271867909261d443a7874b0e820d2c5b686070c22127c7688f8304a62d8a0c1c5b70b760f1400487510e9e037c22a861103062d4a22ac5b70b760f143a58fa9029e3e7c4da80431611053e1a7834b1ebd04a63a8874d106903be05083c30a8e124c3a8874f0e962f6c0a78129144e1394284800901b6037c22a80ef00ba105403d8077027a2cfc4e0821f10821d3c3a587410b7616a41a88f7b089a2b545de85770116047e2d080bb08ba212a077c4550e9e1d2c4b187410b7616c41a8834f068a10840a28109108203bc05f83f3177a2704090812315aa2e6c2bb808b060616840a8811f108903be3a5874f0ea22f6c3a083eb17ae166c4e082250ca621ac3b5884b0b42159c2b68bd101de2b52420c7510e9a0d2c0168f4316de3e0c41ac5d30c59166e2dd8351069e166a22ac74b0e9e1d445ed85bb06a20d3c22a84611f6a2ef44e084150b37027405f45198f26221442445098e961d3c51385bb0b6e0d441a783c5175a14240618045138114263a7874b12c6127600f800e8253053c3a7874b12c602841e185470a122a34174849d0cfe2d9c0658129001d11763b5878a82531d3c3a58a8d0ea22f6c3a085bb0b6e038c56a83c5175a03ac270845d17a215cc7ab805d0a3216ec2d884210e9e1d2c0a3859b02520fac5de45198b7616c421083cf0e9e1d2c0718ad50b362ef41f58bd7021e15b4621813909321e8428c876f1081166e3a7874b0b7616dc1a8834f078a030c5d689c101d600ac0458bd1071a309a24ec0a1093a176c74b45098e9e1d2c7d580c716ce19fc24eccc1196616ec2db83c50e9e1d2c1d78bac829f1d3c3a5816102c62a345138fab018e2f9c33f8b6681430f0c3a7874b0b760d441a7841d113202840b280c3138102863a7874b11320f0c20e80a10b22166c26c84e517a2289c24e81090e961d3c3a88bdb0e8216ec1a8834f01da039c06181b915aa2704184814e893b1d2c44c874f014213645e884e5144e166c2c8875117b60f0c20e840d0a8e1d042dd85b10b520d441a78345028a2a34174849d0a6e1bac39288950ece219c0618b73138112763a7874b17ae1d2c3a7875117b61d042dd8351069e03b407380c303722b544e08309021e053e1128657029e219408fc8a30f45028644c83c3081a009c1b3835f0a8e1d047db811f014214242d040a187860d7c1b38027081a22647db84930bba0e1c20e85b106a20d142c980a1028a1272050c74f0e961d442dd85b70b5220d45eb8c4b15aa15dc5de844d001e028432585e70795312e090800f01c6036a41ac74f0e9616ec2d485690ada2ef456a844d013e003a24ec5470e9e1d2c3a085b10b5220d45eb85330a6e11dc375849d0e4a3e7441b483589261d3c3a587411ea615b45e88ad501ce036a284cfb5001d047e2a3874f0e961d042d885a9108a211c42487710ece1da43d1879b106a22543c984a1093a1c9433f84770dd62d9c2988bd70dee14542888509173604e46258a8d023e031c56a8a27029e0ca40804fb78e9e1d2c2a38741068a0c9c17482dd05ce2a345cd8b3f1eaa0424091811f001e2f5c56a856d1f6a168442287710f46053a7dac74b0e9e1d445ed85bb0b5211542308bbd13820274226489986ce151c3a0867909c6128441a88370ece1da444088990e4e0cb436b43c389260f0c7d9c35f1f610f0e77b89471d62174c1e1867919b10f0e1e18cb09f6317745304f79804e3de21e1c74f0e9616ec2db836706d20f0c5d64879911a21e23aec75d000d1f461af87d09f3716dc2dd83c50ea21d3c3a685d50c22181c5a985cb1f353a5e3a7874d1d2d3ebe065800e9f5b178c0c54fab8e9e1d3406480c70d3d3ea62dd85b7079a1d2c7cf8a1e9f4f1d343a585bb0b6e0f340228bae9f4b1d3c3a6874b17be1aac5e94fa38e9e1d3434e80d50d353e7e65883af197d3d0e3a785b70b760f143a58bad144e01245954e9b8ea21d2c5128b2900922eaa5a9c7510e9e16ec2db834f069606dc1e285ed0c0d1f4625a8b5284a719ec17182530dae1f4444b88809d2f19a474d4bb5840a06825d9c1a9192d0e3e1c78e970b852dd62dd85b7069e0d2c7a14b5f8bc609c47624949841a192a429c8530b85251e77b8b5f04962dd43a687510c62073c3a5894712921d3c5d98bb51f3e19e47d18eb10ba61774496cc0918f232c400c892c9f471d343a881e10c612d7e3a6874b0e9e2ecc5da8b5f1dee19ec7cfceb10ba633627ccc7f702f53bde3a8874d0bb618aa774c79b112e1e425bbc76b10d52dd63a6875103ce18c2308c6110b8a183a404c7510e9a18b2351c86d10111a7e35185c70d3d2dbe1a7834b037d060e3a8874f030606043084b6d8ea21d3c3a685d50d36172c3034b538bc229860138388942700cc00749a58062003a498cea10ff506e63a5874d16f21d3c5bb81b90ba6176c66c867916de19ec5a985dd0b6e033c50985df0b760d3c1a58f9883731d2c3a78b770ea22dd43a68b790e8216dc2d8862d0c5606e449885950b36138c27384eb16de2db45098377096e19dc0648a6105d21c9c44a8767090a219c4d28b73844a195a498c1b90ea21d34315874b0e9e2ddc5bc87410b6e16c42d489310cee19e433d8b6f16a612dc06780d5081a) (ReplayFast.packedGroup 6 0x2d43b3879b0e9a1d2c3a88bdd0a9e058403a85bb06a20d3c14f806701950a562ef8ec28373058409d40b58e961d440b0874f17b61e4405a8a2509d60a8408040b580ea1d2c3a885bb06a20d3c05a80cb818626fa05ac74b0e9e1d445ed876b179e137442387a50e9a2f742a781610e82032c19482950372039456985730b4202d40a940cb91021d2c3a8876916ca1d3c5ed876b179e13744b08741070e032c36986ab037203a6074800e8ed71d2c3a8876916ca22043a78bdb0e8203b40dc8295070e033c5e284e30dad1da63d287910e961d440b080750e9e2f6c2dd8351069e1da4512876b0b2213745e780e701da2b4c0dc830902a6021c05f89bf0e961d443a78bdb0ed613745e785910f221da4512829b0fc61e943a68bdd05d205843a080e701da2b4c0dc8309066602cc0a9476b8e961d3c3a88bdb05361d345ee867b0e82220436b47698536058427581008eab007c0ef81888da322143c945098fca0cca03ac74b0ea2007c03a85088acf175c30343ff8ea21d2c2f8864a81ab1d443a7874b069e0d2c2f386070bb23db432540758e961d442b38a250e9a2f744b0834b068a0ffc17482e305ce2a2c5b28b3d027a03547aa8075137e01140218bab16522dd47c181811ef217f401a8b5287ff1d2c3a7875117b6159c51282a109d61d345ee874107fe153c2a38a8b178a03545b2867b0dae195e0b188870eda1e540804653978a03545b2459b8bb63aba1ffc74b0e9e1d445ed8567144a0a84275816300ba1d345ee87410b7616dc2d48351069e0d2c018802b0066040406087910f2626fc3b387690f36205c3f28849053e2a2c09e8f7b15a6166c2d0856d0aee15cc5ea8bbb179e11341f580f3079e251c0dc83ff06120d9c19983c5042e2eac74d8b511f3e06dc32285d90c0d166e3a587510b760d3c1a880c1137e16dc2d4845708be116c5dd8bab128e113420783c48acf01743a6874b0ea22f743a78bdb0e8216ec1a8834f0ace038c07480eb0056032456981b9179e0304545815f052a0c2426e8573137e153c1748f1101723d5a2b3c01f0ea21d2c284c961001d0e1e3a6874b0ea22f743a78bdb0cf219ec5e280cf16c904a63b787da8247228c3ea40c98e9a1d2c3a88bdd0e9e2f6c0648fab178a19e43a5874f0ea22f6c07480eb03721b1c5e786ab19c103be44380a1909e1e5204cc7510e9e16ec2db8123078a02642e98611025207845a940998b6e16ec09183c501de02843a8874f0e960d441a78f9f12822eac5d68ba317ca336433d8b5d01aa033c06b8a791f520a841c38b090446010c4da80c301820174788800f0132026c55f830d16990e1e0918f9f0b6e16ec1e2874b0e9e2eb40778cd90cf62d743a8874d069e0d2c0e0814f0307177c31641238e9e1d2c2dd85b706a20d3c1a5835f004e177409183cb070a10740618183175a27040238b2b134a06fa0c1c5dd004e0d7c2dd85b702460f2c1c384ab070a107420680ef0b521424226834b069e159c0df85bb06a2030c2db83cb0e96336433d8183136a2c245ae8043019e287a2b3c7510e9617cc107864a83071d443a581830bde25220c1ccd3197e1d2c2db85a909ae337425f81828a1316ec1a7835106be177401385b702460f2c1c2841d01860e1c25587510e9616a41a586490bde17cc26b81bf197e334c66e84bf174a060e4de80471649048e2ee87510e9e0d3c1a581230c0e18442f68ec3036d048e2ee80a10e9e1d2c2db812303062f1a22ac02d001d048e05087510e961d042dd85b706a20d3c0918455128e10747b480c3178a2f044dd816508c2089432b886710d221ac3b387690ed622543c988830fce14245b085670ca6166c1508295144603b40dc459b8e961d04080859a8ca71d2c3a084eb0da2166e51180c701ce03b45408ac703720ba418483328acf1d2c3a0850916c2166c393832d05d21b5c54084eb0acd166e3a587410b2a153c36b8a810542159e0638a228a1319ec14d83c30b2a1b5a22ac5dd07ea3ac214fc2e90275048e050829f0bba16dc09181839ed23ac2091c4b906be1d443a6874b0e8216ec2d885a906a20d3c5e28fb1081a107406189bb02ca1184112865710ce21ac3b3876b0f36212c0c18bc3091a14c429987130212048c540854f05d204e214fc5dd0ea21d343a587410b6e18ac3168ed51ed212145e289bb02ca1184112865710d61dac4258455178219cc14f44558b6e16a433a866f09ad0f0e33d8afe853f1d2c2d885a903062f0c33a8530830715047c040ef81421d443a7874d0e961d042dd85b70b6216a41a8834f1dee176c07784b5081a10745e28bc70d36030c33186650cce26ec26b853102ca1184112865717822f0c43585410ed6212c7c040ef8e9e1d2c2dd85b7078a3e6c7cf8bad1f36176c050834f06963e843a585b70b760f145d184ad127e3e6c77b83f50cee1d045848cbf1962334c14f801706de1fbc3aa882908fa137425f892f19ba29e43318fa281431d3c3a6874b0b7616dc2d48493014203bc33c8183078a0f0c2ed869b1f36198c33384d7197e32c466e8cd3075e12fc5d243c38b6e16ec1e2874b069e0d2c6598cc1075e0f0c22a8b090382127e2e98b5288ab1d443a781a70c2233621e1c74b12823ada0c1c0ef0cf2060c0948cd904a71d443a685db0c59060e2dd834f06a200ac06080a10b6e0f1407784e30cf2))) (q (q (ReplayFast.packedGroup 6 0x146408040758e9a1d2c3a78bdf06a216ec1a780e70186270c0b2807514520a84275833d110a1e4c08040758b76034c015874b0e9a0d3c1a880e70186270c3a78bdf12d201d43a08faf16d2003c14d80cd1792138c33e86d7110622140cd433d8e961d342dd834f06a2039c06189c300ea1d040cdc86916e1039e3a6874b12d2007c073800e826f1eec0ca40e78056034a06bc2050399034e24f80d701a630cc072c7510e9e17ac071c3b90acd034e3a6874b06a216ec1a780d30182270a069c0e30336124c14a80d71832308c00e874d0e9625944b3801f019a034c5f68a29151e011402180651f320dca071c0e3093e1d343a589690cea133c24640e381ae308c0718c370e9a1d2c2db85b10ca630ba06bc1370e9a1d2c4b4874f06a216ec1a780c1138619e406b80e701ca2de43638fa5015e127460840d7852a127c346834b069e0cf40db85d301ad0cf63a6874b15ae0cf424f85bb069e0d4406089c301162efc1cc81370d330a1407e46798e9a1d2c3a78bdf145213ac15080750b760d3c1a880c11386118411281650e82040433c87948d1b0a543a6874b069e0d2c63c81c10d1a2ecc596468d852a127c09b834f069617e414281c103450cf63a6874b175e0a5424f813701c61d3c4b4875106a216ec2db85b1069e0d2c06089c3015e011c59681c10bd60ea430384cf0bae12dc5e4833d17f6303424c8c048ca712dc24c8bc889bb179c304449f83361d2c3a685bb069e0d4406089c3004e00942db85bb078a1d443a784dd093e18422cdc40f00fd0cf609b874d0e9625a424e42538ba618220cdc1370e9a1d2c4b4800e826f00cc3a6874b0b7616a409b8c33197e066c665844d084e2efa09bc13701a9066e3a5874d0b760d3c1a880c1138604dc5d7800912d230cc26e8f9f015e17941c2840f181103563a8874f01aa184209bc7510e9a1d2c2dd85b70b5204dc4e1825308460e7422683cb0bce3dfc0f881370ea21d3c2dd85b7069e0d2c1e583c50bae18240cd81b7067a166c3298eed015e2fda329c0af17fd166e00481df081e020219ecc271dda307a129c74b0ea216ec2db80330796179c3244151909e1e3209bc3510b760d3c06040ef844a118405d40e384a61d3c3a680e30bb603bc09b869f0d3609c42e580330ea21d3c3a6874b06a216ec1a7834b005600c405f8f831386182426e413781de00cc25a874d0e9616ec2db8f9b078a3e7c5d740ef8e9a1d2c4b4800f0e9a1d2c77b813701920334077413781921d3c3a6869f1dee1d2c4b48faf01df28a40778485138503be3a6874b12d2003c0138f9b1f4d038e3a6874b12d2007c071800e81d717a42e840e39dee03bc207874b0e9a01e44e1807b151e007c02e896902a20f3c03a846102ca1d343a5874f17be038c56b833d177e0fac5ec8543021e04dc3d087ed10a23e040758bd2867b01d4230822502ca022c2bb80bb0f12228c40e843082a328a406c80db0d321a3402180451f4e2cb45d781358bf61742077c0750e961d3477b807913861184112807b151e007c02e86770e9e2f7c4b4874103de0cf4084849d0ca617540158151177e04d456b80e301de28a20a8c7510e9e16ec2d4844d0bce0e74303413582ca022c2bb80bb0f121e2c451886d0f461e740a8832702690cf63a6874b0b362f644b483510b520cf400786ab15ae00ac0ad459b8b6216a429b85330cca166a355c07508c208940b287410a86043c09b879f0cf3213c43786548ca700cc26ec74d0e9616ec2db834f069607041e58b2d008e2eba14fc54f1f2a0a7a1c3c4cf01ed03be0b182a109d6040407786d6829f213c3cf40d78ea21d3c2f5860881a31d443a685c50c59032e2ed85d0819319a4062409981322a2453981191485026604c8ab7021e2e62062c3610bb63c7a05ac361087e0fca04fc74d0e961c5204cc113021a2b4203ac0d700ea026405a8c0c81331d2c3a8809f151603144b08a130ea21d2c3a6809917b903163a7874d01a2034c34f40b5816a1d2c3a885bb069e0d4403a80c3137e035c2d88345013e2a2c0a289610b6e02bc61b80c5144a01145d580c90012009c21083c5087e0fcc09080a681931d2c3a889611d3903163a58751013e2a2c4b080c4816b1d2c3a885bb069e0d4403a80c3137e027c5458961016a2ca40218a25018b0314064800e816b01d43a587511dee035c606874d17ba02d45d580cb0131035e3a58751013e2a2c3a68bdd0e9e2f6c33c867b0ca5032e3a587510b760d3c1a88075018626fc04f8a8b12c201140578a25186e031475240b58e961d442dd834f06a201d406189bf01ae3bdc3a68bdd12c21d3c5ed85b701962d9433d8c0d015e30dc04c802f001e009c05a83cc81af1d443a686308197053c05ac5fd1d61027e3a6874b0ea22f74174854f02c21d3c5ed87410b6e16c405a87670f36225426e87270e4a19dc33c8bc5070e04e451284eb054204043c787711072032c59e86270d563b5425b8477013e0fac2418bbb179e15bc260838b0131027e26e874d0e961d445ee82e9016a1d9c44a854f0e821c943a78bdb07862d943938679178a05843cd81390d56035c4b08109001e0d445ea83f3021e2b4c04f8f7a8d57042437580750ea21d2c2dd85b10b52108429b84ab198e2f52065c74d0e961d445ee854f02c202d43b3879b053e01d42dd8351069e019406544dd928e) (ReplayFast.packedGroup 6 0x16847ac87ea8f771f8419947b586661fb43f547a182aa029a3cfc5f1089200bc1d5448586b212fc242479b8ce23cc23c6c6751e611e1e0f881cc826f0d6409b47858cce17423b5c8a30f8d1a6674a87aa826f05c409b460f88c21684425886d10d62dc22dbc5d30c0d124616681cc890b1444772439386ca12421bec0310d310db6102802d03490d461b185d0869f081401685d1047e06921a5c2d30399065e0158011001d033e33682cd032d025e04b80cf068b0b34129c66f032f0a1c1244097819e16ec3a580d10ea219242d4864b041a11341b184231d1e1d3c0cb8c1f190a0d6412983450a5a0fc42e98607075a0e4c3ff887b0f0a20240f881c3025e04b40a3807b17ee014404b43458e9603443a8864908463a3c0cb8c8506b21e6c1cb87fd111a20ac64885b70b52135c0678ed7059a1e8464f425381a23a3c64b819781a21d2c3a8864b041a05c406785bb0c9216a422681f108463a3c3a782cd0396073c12981970c123bb40d381930f6a22343d582951daa31ac7548ca684a73b5c66f874b01a21d44324864b041a16ec2d4844d019e0b3421181f104a619d43f185b70b5203443a587510c92108c32581f10b76083422680cf059a094c33a84d70b8e1d2c06887510c9216a4325820d019e0b34434878c84a732fc124827306c61f5425c879f0fc5065e2ec85d7032d03563ef8786819f035433a85bb0e9603443a886490b52192c106844d06c6174406785d71d1e17640cbc0d10ea21d3c2dd85b7069e0d2c0db83c50c1d033e0688e8f192e16ec3a580d10ea219242d4864b041a11341b181f101aa19d42e8825307e20d447bd8423068a120c1b68197019e03e47cf82730f7632fa0cbc0d10e961d44325820d0b7619242d4844d06c6035433a85d104a6065c123436d81aa12ac1a2c0d10e961d44325820d0b7619242d4844d06c6035433a85d104a6108c24684b9068a32fa0cbc7510e9a065a1a2c1f10ea21d343ea8273032e0922129c6750b7616a4226836308460fd43a08491091e0df425c881d09263e7c1298391197d094e3fd888b0fde0db46584197838618c206ac0d10e9e1d2c06a866f050e1b1206ac5bb0e9603443a886490b52192c106844d06c616c476b853507e20d447bd8e8f0e9e16dc1a7834b068a135c0cb80d504a606dc2ec86070ba20f147b4823b081e051475c425381a21d443a7825281ab03443a8874f06a216ec2db85b1069e0d2c1a280fd01aa0f147b48379081e18240a2876b036d065e068874b0ea219242118ed710823372068c5f30bce325c0b884850bce07c42e580d10396092412381cf04e6092c0cb87b5111a1eac14a81e718f23b6c6044485890a179c2f78cdc87e714b41f944858bce17c42428c968fcb218c43e476582de3b72242c485010e07343b287510e96193c0e485cd0b9617143a7874d0b5205c444a827304721a7466c88830fc9224643188908fcb32fc1ac848502e216ec04385a9089a108c2e287510e9a0e5c3fd88011116218c3f7887d0d6218ac14a8ed50fca32c41fa8c790cfa00741ba48958b96091412587e5997e0d642dd8485010e16a422687650b9a172c2e287510e9a18ac3f287411f19220e25c849110d31d0475847658be217cc3b2485d811a023c4c6479b8f36326a42bc1e703951f8e3f18cbe8ecb17bc3b285e719b91f6e16682488f37321425f8c908ecb17143a8874d0c5a215c2f3864503e216dc2d484d703863e443cd827310ba14043ed8cbf192e334c1ac81710ec921763ed878d19bd1f6e3ed8cbe90af3c540e682cd0bce1d443a5864f0846210665f8cdf18a63bf466944858be6121241cc88d0ffa20d61ac8392903b0d641ab8ca6890b17c476b84848f431e342808480890b12143d047e58b8a1d443a6862b07ea073c2e2829503ce3b5449644858bde12123eac3591de63a2a3ddc3591df63a2a3c6c74d0e961e3403a8b910dde2e3a242c20d090a073416687510e96179c3278423088a3a343dd8cc5190a32ec6238cb902e2145402d86130eb51eee3dd87d50fc733743edc4bf19a51eee6718cd718b6333c2898ee6890b12143dd80d1838603423ddc5cd0b961eec2468ecd048d12162e685cb0f7612440e682cd0056171475885b10b5214dc1f581c90b9a0fbc24280a88f771734015800f09721d443a585e7041a193c0e68423088a0b3474687bb198a321465c8c4702e2184c02d85170eb51eee3dd87d5872e1ff4446880b18a6332c309805b0a2e0fa23ddc011193e316c667817100b61e523c6c74d0e961e345c647a5819e03e23d1c4231e311d7e2e180070ebe216a3d0c5e718651e7e29684908f37172c124479586b20e5c00387fd111a1d5a3b2c765032d1e4e75f81948f2300ac0aa80ac8f1b2f2c3788bcc8f1721742e140758dfa1bdc03a47898b9a171401183848ee3215c74f476f82e23bfa3b6c08b011a2a7a3b5c2631d711a5654e89ac8d131a2434a85d08ed308c405f47678b0a135a1e4c475046e03021e3c3c70b6a0f223a0c4631ecd1b1e23585530b7d19563a486548d2f1a5c2ad87308d571d3415786910dc9026e04d800e8d1b0ba439246798bba0e12329c5dd0711159e277858308ca16fa28cc36908b2100a271c02b0149127e3148fb0867b137c080419b804a3dba09dc16500ce153409d40e782c20b94032813a81a70a8427580cd8b42)) (q (ReplayFast.packedGroup 6 0xa5402c8c7902de027c1f28b7f0ee1027e04b8883089201d461987e1192e0a5463c805908460ffc0f885dd1d620fd404f880b1d222ecc0c943e580ea2e9c65840e5803a0dd2068c0271d3901d603a83ad01a21d443a785b680eb16c403a80e5012d01d604b88830b6217741af80d10ba2009c365867300ea337a04fcbff19960f941f186130a02027c66f45b197fe1d443a685bb0b622ea42e9862d179e18aa5d4c29518f232c400e8ba706e23a845bf816f17fe2f946654ba797fe332c3a8874d07ea0fdc31881e718112dfe5ff8ccb0c263b5c66f4b7d8fea1444764847e8fab108c3ea474b9df2064a2d4c35b1d4d121e139824b048901d62ee83ff0ea21d34243862d038601d2243c5dd06c21bac5ff83ff01a21d443a685b10b52174431681c316fe14c424384891ec200241d4407580ea1d343a58b7c96ff1d343a58b7b17521bc45d34b7d96fe1bbc5be4bdf82de00745ef4bff97fe025a4c6c98d072d288e5118f189807133c1c94bff81a21d443a5843d0c91027e1ff87510e9a1d2c388809f0b8e3b1a5fdc4b911451c0e448870297ef126423d4bed83ce07225f3c4b701b92f961ad885297bf3e5c1b94bdd8bbe17425edc39f0fd12f5e2888480929301444a44bd5803a05ea496c05112592f4e3d58bd19d2206525e7c1e708412f361f288399072202a3bcc77910092f2e20a83ee926324c441a4bc985521b9a5e3c14505ea037a5e2c55d05de05125e1c5510a6d2f06190815a977f0eb43054baf815a029c5d6c22b01852eae25f8396974b1ee40c94b9b873e3d925ccc4930a02123a5c8c4b9171f124c2464b8d8bb22de62f385d096eb162c0ad4b7385e6089c1a94b718be20e9a5b7cc0518060d4a5b6cc4f189a0d4a5b4c4990d092d9e25f839496cb3d2439b4b63901a0f9a5b0c2ab037d1da6237876896a711f41d684b907512d4601a802f1ac52a2e21d8a8a969b0aa437243bb88760eec1d34885884e221441a4b3f89720e52254c4a9091d22561d68894967b12ac3f7452585661b9228fc51f0a4a16fa596c02307092cae3d4893e965319c41c94aff9dbe0dc256bc42710060e5a56ac0170eb11dc61f2880d0ee12b4e1d68380958f3c8c23f4abf90060e5255cc6650baa1742547c389092611fa3c0c37100e21e043fc4a8d85421f1a545c3b5074d2a262f583b9074d2a060138382927f06a449f4a298bd628a253cc0150ec129ce3d3833294c33a8c1f44a43804e0e12514c3b90751289e1fa84930711289627886e49447140424049c386be175c2e849c1875a124c7b049bf83521dba44cc8990e6d223644685c2937b3a8c1cb49bb870a0e241d68493134b0e544c6cee308f925a600b876092cf0554271488b8bca222a4b2c46f0181258e27f80de84db09b40c649618e0a1742100c5f3040206b40d0441b88360e224a4c0af00e1251e1d78394912b22541d3494198c61f1a49fc01502f524be25c842307551cae332872b0e2d24b605780130eb21df403848a3893211f244cc84d114d225e09e8084912b108c1f2488d906211f2445c029031922161f283ad07ea0e1243dc36114251abe39986ae90eb144c240486d884e0e5a431c6b309021ccc280871890c30c2c7a5485f82c23d5a42dc35f1571034e0b180d2853f058414f485186ca3d8a427c1611e21127e1af849e867b058c19e45198a8a1462346c7450d190f0e3a383c290871d3c7c2482585563cba3f6c74f1e6d0dd61ab83748daf1d1c36b46d58e8e1b5209cc16102711cd63a187348e6f1d0c39b436f86ae0dba1b9c35706e50dc61ab83708da71d1c36947218e8a1c820bdc16f02f50e461ac8390872b0d641ca417782de05da0bfc16f02fd05f60b7817c82f305bc0bc40bb82ca02ea080c16302011c8e3a287228e4f1d14393471f8e8a1c7a392c7450e490f961ad83e487cf0d6c1f343e386b60f8a1f4c35b07d11f163f687c48fbf213c41247a7909e1e9a003c7df000d1e063ef87808ef31f7c3bc477f90861dfa3bbc8430eed208e4368822903321b440c47cd90da1f323e0c86d0f8120de4428836900f221440347d7910a1f5a424c897109120fe44b883e902f225c40b47dd912e1f7230ac8a30c29212e43188748f33218c3cc477d90f61df23bac88d0ee9185642f86149093218430a45c390b6170a2d0c8510b41211e42585a0908b21242d047e9908e16823f3c8450b410cce3f483328ec71f9c19940078ec6001a3abc757000d220e3a880d10e96192223ec35d08f912061ae8480832b05c40ca419182e206420c9c17103250e5e1ac839682a7057c0a947418afa1d0234bc74d0d2d1da60b687688b37008c2cd467986be19e2329c35f0ca503be0b280ee90fb1d245b8486b86be2982434c0331f1521061af8f78903b13d47b4480985563e0a3ffc46b1ed51ff60108f068fdf0d7c79e47eb804a3caa061c16d018502f60b680bc818305b4060438586be0e1205fc16d017d05160b4814487df0d8c1f7438386be0e0a1c4c35f071112361b2848c89170d94245438186be0e021d4c36107510e961b083a4874f0d841d3448f86ca123a1f6c36307d90fc61b183f08dd31d3c37446e78e9e1b9a372c74f0dc91b8e3a786e28dc31d3c370415b82ce056a39fc74b0e7d1cc63a68730879305b41e443ff87fe025a3f1c2f91ea91f862f98e8e8f7b22143de47c78666) (ReplayFast.packedGroup 6 0x14c0288f7a9ebb3d746148beb00ae3de27c1c66d1e613e060b68167041a11140554f7f82da059c017843f014d3dee615852d18293d767ae8c289ef30d241a1834d06762dbc2968bee9ee70ebc6224c299ed63dcc6148057115e31227b9cf6b00b201545f5813982da05a409c4f6f8056029a7b6c16d10153dae0b6816700560834052438782ce05ac1c34191803e06427b4c1010da214227b3c32706521eca7aec16d082a202a7acc66904892fe60448c168f67311c0dc4191832200243f04191804e2fe40048011069205b40b38343069a0cec0b58bf51eb200945f981a913262a4c7ae87b303223d8e13980f48f6705a40b587b90f661ec43d4837302fa124c7afc24b01b93d76004816d02ce07c404480a517d53d661a4834d004a06da7abc2ab0546068a7aac5c705e60bdc319419b84c6066a7a9c1dd04d93d2e28a84809e93174c5bc4f43884e1e523c0c3f70f0130de114822d186d3cf61528229033206fa369c2a10da53cde1ab835b1ca53cbe33a8f2f04923cae18b815b09963caa797c675063a03c40ad8f2b8b020e4a793c51508fd1e2620787889e3f13d427683a883d307b40f483529d9f11f476783728d2f0bdc34b491b887e0fba482c5ed0c151a7e1138352893f127c34f48fb888a0fba469c4f10dc1232e3b9804c88e711cc06047eb8fd60d4a460c3250b1a056a45ec49301bd22ce05788b31196012445e48b99182241447d88b89183246c460808f11a5246e04488fb12353c4610183528eab077c3aa4f0983c2177c3174f078aaa18aa3aac1c90396309c3aa4eff8932094277dc6f10dfa257277cc57f0e1e1cfa77bc32306320732779c3ef1e320e9c1d58ce18af63382776c2a5030d3ba61fb83709daf07842ef86329da3161c5e048fb811a022c47d47558042077c3aa8ed11dae0632772c51108fd3b6e00481cb039206240c68ed505d63b6a771c63f03913b5e1758ed69dbf17c43264edd8396072476dc3151daf08a41a94ed5831a0aac0c44ed183be00843aa82ab0319061601281849d9b15642df4ec383120bcc0c54ebf83ba072a75cc2ef03953ac610381a49d5f1f5c2844ea9875e0dc2659c0350bf20eac2698cb29d4f0ac407a42ed839a0bb40e44e9f83f608cc0e44e9b83ca072a74bc2c3027f04fc0934e8f88ea08dc746cbed017d32ce78c803507de32cc670c4ef0d8d337e33380ca8d6f0aa45e486e90d6e032a162c1e5058a072a66ec7f3101a3e4a66cc01f1831202e0f3880a834317e401a81a099a7072418982a5118d06860d082a5039a0c4c467c8cf0399333e0f28352998f081c2f98cb1062e072401881a5034209f446348cf8392231e11782ed06a523160ed8352916b0a941a948ad83ae07223f0c16702d61f82050c16702d605bc0b880a1115a317c66080090fc122be0b38169059a049a456c0a102d205ac01280da915705b40b38cd881431f4c050802706be334c00740a1869205b40b48343069a0cec0b780a10fa62fcc09cc01f1e110286667813903c202823e9c02502d205ac7934251998e0dd209cc05d02da05a42de85b306c622ac456842100ce22ba050cce1199e05bc63281cf0926337c66e85ab02da059c0b485b302d605bc46788b9116a22cc1fb83fb18de0fc476588c505c20a6412887d30142053c19e813911b204240868483118e338e167853499c305bc632817118be16e40b685bd005a00d460b8c69078a0ebc05788ca99bf05bc632817118be001400183f506ea1fcc3be807119ba00b40578c1699bb05bc0b88c5f02da059c0578c1719b308140524ccf82de05c46678c5f19af081c0e444d58bea1352669c16f02e200c462f4ccf804a177c665c2630319331e767847e965706a40c98b2b0f65331601380da998305a40b580da997f19d42464cbb8c5a18bc17b8cb98abe1cc2659c5f9074d32c610381cc994f13b464fc5830b7d1b0e2f7873b0d85326e00480111d2a1dd47488395009e065425c80ff04e603ea64bc673048d3246309851707d11d6e1ad875a990b19cc1224c79818608ac0e44c6b85522d3437486b70d7e3cc262dc4f10dcd2ae62f38ab898a71344336848c8fdb0acc3f64c4f8f7e074a527c40d07dd260e4c1806700d6267a4c1ca4f00d2260a625c237018517f627784fd01f504d62fe813489ab00cc26a83aa988f3ba40804c4389fe1ba261bc5cd0b921822619c52b07e130be3358f1c965b10745964c2783920c540e54c238bce19643264c1f8aa615642474c19810a01fc11880c09823174c20f8b738cb218ba03ac07516e5147e03a851e8d8f01d4363456780ea159a606c0751eb9209603a8824981301d47b945bf80ea16fa1a9c07506a530161168bff83b607225f2c075039206840d281db054a0d4a3d1c5010f452ece1fa842307dd220e4418ace94e3043c5384ba780a21d823fbc01d06e61fdc0be4a99974e0dd254bc8a10e6d29ee53d8ac1021a2e02516ca2d1532044c54b4ba985a6072a5d3c16f1f2d1e4e0b8879296ff00940c54ab7911e1c02441cb97021a2a1a41cc6690ba1202e00f80808fc30a1407a47518f5205f23a7c01d06e11d3624c83728b7707c40e4412f859a04ba2dbc52d07e116c63778ab687ff103c1f743e5895a12321c7c42710723e4a14ac6a7071d027e33885d0812f12e4240407597fe01d466580971106112421180751866)))) (q (q (ReplayFast.packedGroup 6 0x1c847d5867702ce05a40b588f10d7202647eb816702d228c4188856d02da26044e585b9069229c455a85410e3e224c44d88a116ee1cd435286e710fa29b43008a2180862912390cfab0cee018c2dc834902da059c0b4816b022604644be88eb138a1ae404c86fd0ad60c144dc8a4105ba1c84449889b11422ddc39a86a50dce21f451e8601142b010c51549b982d605a47eb49b782ce05a4541810d159526ce03185b906921b9c4e9816d0c0217fc4db8043009226ca4dbc16702d2292c0868a94934f25142dc83490dce05b44d4816b142e25863008043160125163318f1c8d7316ac19d873f0d723eda439c06310e62e52441c06302ce05a444148e183c2071a439c16702d22b323c3c06302ce05a45b58aa3021e2972311c62312c11be632387148257174c09546b38e0a1922095c6591e923fcc382862a80c7018c09585058e763ed2095c16702d204ac0318fab18aa0d241a1834d067605ac62b86730e2e1c6438d8733049209cc64b824b0a0a2db437c887310f21acc25c84bf01ee00cc62246f996d21bb66288c410a17179c4e1450582ce05a40958365136d018e0b38169025605b42de85b318b2215c5f78cb1187e018c1b1835f1fca23e4470842100ce2512031c16702d204ac0318fbf1829018e2d5833b00c61cfc0b381690256215c5f78c590b7a021c3768c490df21e1c28285f1188a11342138b3a8a0b3124282850b0b96021c5f185b90b560d240b6815d0b7a05ac7a485f10dce3114226842713721bf45a18b87142a269c31c84eb0c1e2e124dcc16d02ba05ac5a789b914422ef431c84eb0c1e2eea37cc16702d204ac62c86ed18920cec1a48343069a1be42888b6d0cea26da5c5c4230eb51be60b381690256018c2d5833b0e7e1be421186490cb2314237cc16702d204ac42b8bef18b21bb4624861300a202843ad46ed82ce05a4095806318b216ac19d873f1e3207340e583f103e20784314843d187a31147fa86f90dda1bd437d8bd88df31bfc37c8b9c80c7059c0b4812b18b216e41a483430b660d3419d81cd03e2081c2f78c3f00c63f947db8c551762312478c81cb087a0fc47e0864703c231143138c41187a17443368ff516da12dc37f86f909322e2a5d8cfe506920d0c1a6833b0a2226dc3368b6c80c7059c0b4812b00c60d8433789b79e923142031c16702d204ac62c85ef1762312430981cd041a305442b8f9517de02842d5816d0b7a31141ac844d084e26dc53e83e900c63aaa5d8c36303960fc43138f04967705b40b489b717722e0c53e86f100ca019c5db8b3b0c522ec27fac359137d3fce32c85e70c953fc62f78fb69fdf19b426683929fdb111478c4feb844a19527f2c34906860d3419d836306ca3f92546c4eb15193fa620a83f09fcf19a4133824695a3175436c86068def175436c86088b6316c437b86f115a116c62d88aae9fcb2db42888c48999310f46644f69844a3da20a6c22509d60a841748fe5029a3da27f2c54f08c2034a7f1c93b02ce2abc0b48311061202647ed8b6a9fc316e40b3829d05322a5455086930fd93f662dc834902ce22a444f87350d4a1b9433b868f1fb12ae62dc85ab06920cec35d86e715721b927efc167121e05a417f8305154a3f6c04c472382ce04340b6898f05b616e43558b4d1f9e2b3c33b872311363f765bb887c9fb716e42d5834906761af43738ab916993f663918ace9faf1a4434780dc9fab1a4c53f4fd382ce05a408c81130dee29027e8c16d02ce26241128ab094df059c0b48ab3021e29ba538c16702d229c2543c16d02ce26242308457156218ec55549cb82ce05a40b589cb021e2742542c16d02ba05a40b58a6b150e2a144c289cd15060aec15e874505423c3611284611e192b36542810d15993f3e086854f159d274e0b3816902d6274c08689cc9f9b0a4c539ca7302a53f2e0b381690dfa1bc44414ab582ce05a43778a7194e22ad27e4c03103451fd67dd880510691e8e3f887f51d2a3b2441a87a308fd1cae2a9872a9f8f0b040e54c938352324a2abc55702892ae655c873e9f8b08c40614fc380ae001a7e0c40d07e13efe10681cc9f7b3e3c6708b709f7705c40034fb9875211941d54fb78cc6032a7dac66b0e313cfe7a585151e7d3ec61f884631e313eb620385b69f57199439487169d53005c7544fa990260fa245ac2cd004a098c12082470b8e12440e5818b044e0c6c0ee88b49f4f0b340e543f38b1a1cfa104c36307e507f610481fd06a5106e011841a9f4b091c15182488137079c5f6835f083a008c04d80809f47177c76d4fa1876e3d82653c4630ce2307c3388b29194e123a7cfc37107a620d27ccc4a5098a122a54cc35715313e16527857d07e13e062f489c290b30d7442c4f6d8bd60ee42eb860a98533db42d985ab185211dc299853102d2059c16981269edb3db47c08f85084630a40b3816b0a023e6c0048f989edb3e141f58f6c9f3b059c0b5800901ed3e6e1b18e9c9f333e347774f9789723bba7c0cf971f0a0fac48d8f6d9eda3e027cbcf8507d63db45fe8053115e31127cacf9500a2015c5f74f9597d6014c60a4f9184ca3eb27c2cbcb1f093e3625c80f69f1703d407c803309ad3e160b681671ede3e067c0805100ae22bc5f74f8197d6014c4578c149ef70d8c2f4866f1e613de60008efe9ebb05b40b38f6e985330a47c08c291eba) (q (ReplayFast.packedGroup 6 0x29f439f808b0bde3edc7b78c34829b05a40418a6b11060b743a2813b02ce28ec181816b139a05b44c288f900c605740a686f10132039c53e808b0aee3f345468a5f1fb621ca073c6eb0b560cec0b3816900c6220c0418a6b0de2026439f85ef11f216e41a480e71f6e2a1437486b51e9105360b4808314d60b743a2813b02ce28ec181816b139a23e403185b9069205743928893113a227c45087b505260a8414c8a5f10e6296c7ed80990af21cd442686a509ca3f54372413b82d2020c535816714760c0c0b589cd02da261447c80630b7205742cf859708b6118422b8a7b136e29f4310861d1106294c0738725113e1ed414e82930542292c52f88730c0218dc35b40e780c6059c0b486f10c760262041c063029a04340b3816d131e274c09d808301ce0af40a78fcf11061a340228abd11362ddc1808a9f05fe2a940218a951e7a180c43e89b6829f018c0a689d3021a04ec04180e71fbe21cc275816702d20c1404c8301153e05b44c782db02ba18f44db8461029e28b43148ac100ce15340dc886f02a2206c42680bb080210a43238ac2837305b40b3887d131d053e230806503a61efc4338654810705b40b38063029a04344c781690e921d144db8acf0c3a187c560808300ce2f8209dc16d02ce018c0a6810d131e085c1128a9f136e18f40b6816700c60534086898f044a26dc0b4821d145a1884560861f1f9e220c16d85b10d1a22740a7813a81cf059c031814d021a243c16d89d302ba05a41a185b301ce16442ca84df09ca13ac2748ac9158a21cc55e8ab91fc202643da8fd90dd63f2c347873081cf059c031814d021a243c4e9816901ce0a4c1508299154a21cc5508fdb013205e44418fcf1f961a3444e8893114206e42b88ac90d8226cc39189b6837305b40b38063029a04344c7815d109a118439a89b70d4a26ca0bcc5b9068616cc35586911f6a1cc2073c16d02ce018c0a6810d131e0b6c0ae81690ec61ed47b28b77113e3c3c0bc81b901ce1f1c7e7854d14f6187478689b681cf018c0a6810d02ce05b44c782db0b1e19544db80e711061c942d8863b0c7a1db456140e782da059c031814d021a263c0b4861f01ce28b20dcc15d029a0b6c7b281790ec62ddc22e816d02ce018c086898f02d202ec0328067145a29ec3108feb136d05e60b6816700c60534086898f05b605a422d846114f626dc3108a2d00ca313a0a6c06302da059c0ae816902d624ec5578a17135205e414f832f10e61d1c275814d0bb63eac515809906223da45c981b9170618dc41c41b982ba018c0b38aaf02da26a40b58a17065e21cc3a384eb053e05e40b4814d0bb624ec7d58a2b01320c447b48b930af20b8422b808b03720874598861f1106153c426889d0e4d06e63b187c708ba04cc05d414d82d6285c197887309d61d1c14f817902da26a40b38aaf1276018c0ae8169068616cc0dc8b93029a3da45cb8311061a0c243988099168a1e1c3828043008a2c045bd81351e7906e60b38aaf00c605a40dc8311061a026431e8b4483730cbc4398747053e0b840bc816d135205740b481b90f6a1e7444f8b3100ca302c041861d1106153c39341b982d6285c197887309d61d1c170817902da26a40b38aaf00c605740b4821d042e2cc45a281b90c4218f44418b810132153c393845b0af22f6a197c29f05c205e40b689a902d6285c03185b9069205747f1832f17d23c343d98b92865f018c7f1829f05c205e40b689a902d6285c0b3893b02ba05a42ed8fab145602643a1832f172608947b487b50b2a139444f8b890e4e1a3c5cb432f8bb624ec4d3429f85c205e40b689a902d6285c0b38aaf1276018c0ae816906620a4c15082990f0e21cc5aa8fdb013215e419786910d26220c5c4854f09ca1c9c14f889d00ca019c4268b3114f611843108b92865f05ac50b82a110e60a4c3c3893b0b7231aa170c16b142e24ec2dc867705c20a4c150878718d621ca170c16d13520cbc598821d02f205ac50b806302ba0b842ce859509d6039c439814f1fc60cca170c3430b6619dc1708b970e6205b44d4816b142e24ec03185b902ce05a42de804516f6210c2a6854914f62e24021837716020f3425b86710269210e0b689a902d6285c1978b31188e039a170c16d13520cbc5988065043a05ac50b854f05c221cc27582a11ece213a170c67702da26a41978b31043a0b845c9816b142e16e41a487b392c21ba2197c67702f205b44d4816b142e16e41a481b91106153c3ce832f044208945808b93108618844398b8109d6019c3d9479d8372220c0b689a902ce2abc1708b930c422e0422d80670f3a117405d808901162d1431f8b828f3b05b44d481b911060b845c98621170205e43ce813a85c3153c3a2817902da26a40b58a1702ce2abc49d80630b7205740b4814d08c221cc7f1887d10e22ddc3da804305262c043c387ed1fb62dec04c84e90af2211a0dcc17902da26a430f862917262e04033854d05c21e740dc42e182da3f744d4417980c6059c557810b02da26a40b58a1712760d241a185b3069a0b9417082e916622d545cb8043008a05e45808b7b0cee060439881c10ce604d20bccb3116aa05b44d4816b142e24ec49c80a106920d340218045006e2c045bd876103021ebc0e08179026a1a2c63d4a2b8b560cec390c9450e7d1c7e22d80670fd2205c20046b980c6) (ReplayFast.packedGroup 6 0x29b4310861d14a5034e15084eb0dad02e60b4816d1302018c04189cb008a298c0218a4502ce28c405b85db1f5623c45158099062215b405984eb0e8e05741128217017229b452a87e70c06048c07340b782da05a40418063016e043c4c0811713960d0c2d980d30a8214fc29e850314e229a43988043148a05a453288f111de05b44c080a1008a00dc08a8a6315fe04d41bb8671195104560b68169130216e42de80451e5a298a069c16d02d2020c03180b7021e26040698a6d0ada02cc4e584eb0e8e0452073c08300c602cc4e582a106920d340df8f3d031e09d43c340d382da05a40418063016e043c4c0856d0166272c15084eb0e8e059c0ae80e7027629140698847109a206444e8179149a08740a68a650c3a04ac5388a530dde1f1c04c830d0c7a29520bcc0e702da05a44c089cb06920d3430f8a71078629640c080450382180c531414d82da05a44c085b90b7a01a4201804506ce298c30183cc8257039c0b486210c3a294c3928a7081a7020c03180b7021e05a40b689810166272c150874702ce116c22b8a6514ce1884526863b043a0264188812b01a504ee0318083021e05a40b689810086272a073c1690a8214fc538861d14c9034e0b68169130205742cb845b14ca188430e8a5314e21ed444f8724816f018c04189cb02da059c4c480e702ce05b44c4806302d202dc7e8821d042e28b454d86211552116c31e80d2816f020c0b381691462150c0b689890166018c4e582a10e8e057405b80990256034c22d846108ae2aa45588aab0c42187431f8a2d14e22a6c1728725061e2e6a069c0630106059c0b480990ad628c42a180b313961d1c069412b868616cc3758731156904060b3816d13120574301812a816f020c0b381691462150c0b689890166018c4e584eb0e8e057405b81010cb204ae3078ab08203059c0b689890b7205742de8115156218ec543863d15561f9c54d8f01011a10cc022838b020104560ae860e816f059c0318083139614342b48aab016e059c0b689890b7216f4664804502030f2c55340b782ce164c05b86550cb22ac205bc1670ad22aac28781691462150c480816d1312272c1a185b310ce01141cf8aa70d1a17ec53887310c46191c09540b38106018c2dc816d02ce05ac059810f022626244e88ab3020202dc3f68045154d02de04180630166043c0b38113156624042a181690cee176c7d58a2b13720264538856b156a0ba43938893114202dc1958736816f19dc05980630106044c0878167156626e453882e90a861c9c44d8b77112622840b485db1f5624045158099156a15ac080816d131216e41a4811506521cd435286e70c0202dc32a8ab0822b19dc05980630106044c0878167156626e453882e90a861c9c44f81690bb63eac4808a2b01321d0c080815d0f6a04541858786822b059c480816b13a205b44c485b90692011455386050dce1afc35b41018106018c059810f02ce044c0b589d102da2624073c043152102de230845f156217fc55340b38106018c05980b7139605b40b48a21130102de041806302da059c0b4816b023225f450a89c48167018c04180b30b721ae43f680b702da05a44e58981008a298a05bc08300c605b40b3816902d604644be89c5008a28ca059c16702d229bc08c8a3e8107020c073806302d229ac0b68985044a26dc0b4816d130a0884525821714ae0874528816b139a0d241a68045016e02cc53b8603038206fc0f7820f17d5039e0b38169010628ec0b589cd02da261453580e7037202240458a5714fa191c09d832d05ae296c0bc887309d604040b480830372059c51d816d130a022452b808b14fa191c5358063013204540a58303152e1e3a09dc11502d2020c0b38a3b02da26140dc808914ae018c0a580e714d60c0c0b589cd11f20d240ae834d008601145258a77027621cc3a382a10f7622840a6873701321c14321813517ba070208ac16902da020c4c281671476018c0738a6b022a05ac4e688f711f202841a185b3053d06e60738169010629ac0318167147604540b589cd02da261447b88f901420d0c2d981b9053f1bac39885db1456026437d80370ebd06e60b4808314d6018c0b38a3b022a05ac4e6816d130a23dc0508043006e292c3b087af03720b6416b8a5102f6296c404818101ae305a0dcc16b02d2020c4e680e702da26140218a4b008a29dc09d887305421d1c535816714760c0c47c85b9069205742de834d06661eec3d388a1029a06e43828135079606fc0e085f917b906e60b4808314d6059c51d830300c602642bc8152829b05a40418a6b02ce28ec18188f900c60d0c2d987310bb628ac04c85790e6d04ee0b581690b723f5c3f640e782d2020c535806302ce28ec08a8883029a152c2a38a7b14fe039c09d871502d605a44e6816d130a23dc0508045006e29dc57f814f86ee32da09dc16902ce020c51d816d130a04ec53e814f0112191c52b414f810605a4441814d02ce163c53582dd0e8a28ec181816b139a23e40ae8fcd14be3f6c43982a114e504ee0b48083110605342a38a7f02ce018c2a58a7b0b1e29ac16e8745027628ec181816b139a05b44c288f902ba022c7e68a5f1fb621cc150876308ba208c05d804500ba29dc3ff881d079e0e2c21740e79106059c0b48083147605b44c28a6b11f2018c2d5833b0dd61bc438e80e70132))) (q (q (ReplayFast.packedGroup 6 0xc0e45585c5040a0db41818cd301ad1c8e4988ea88e3f3a545b3470b87ea1c2a38ec3af10691c5616781ca88bb144c02d845c8e170eb41c14705841a072237ecf1907de14041fa82508def2d8c3f946ef8afa2f0a36bc5c7058e092418d81cc8dab01f44b280848da70abc37446c382d205b403e411b8262046a360c3ef0afa14d235fc2f305d6072a35cc25906a51ade18d8074883f0ebc3fb4143803e107c0a180848d6b20141ca441386260d4a204c4090825130e2e385c509851aae38586aa8987130c78f848c8d570bc439846939e323ec464f468d806209f475381a28d1305ac0b480d88c8308ac060463b840e0bb2311c44d0afa160c0de460f840e0682286c50d08fd182628983e68c0710f478c8fbd07dd180614282448bff0d5c0b7878b003a16c22fdc16f0f163b640d4893f0b1e1dba2fcc5510ab20fc22ddc4f70dc116c602d80068b431314252848c8b3f007c06f459d886e10241f74597872e108c5114595875e24c41b94593859e04ea2c8c1a9127e064c2c7c1cf0b75143e0b7850e8af314ac6198ca71e3115de2a885be8ad7144c02d8eac87b30f6423f4569859a091a2a7c03307510f6e198878a87af0f5c1ed845c8a97174c6c145498a22184c42c454787ea03922a0c3af03521fda29dc3af0f460dca209c4130b7d14e64198f268a1f21641cf850d8a020fd41f84503875a0fca22fc49908bd137e167885683b30764230c1ff0391117e23e882b10523a54750837517660e5a22ec82f08fd10be02c888488070d7444643f386ae2bfa1e1c74310c10eee02a878085ff01647a1412b8bbe04aa059c2ff01650e7e00e8a9887370d5c56a438782de29e208bc5e7022d0cc61ac8fba865f10347c2432d80262522195cfc518f106860d08f28865307ec45640d38d22034a031c4eb00c50c9e2f48ad0861317a437b4303805a2ed2174c5e1004e12d47b041bd8cea0e4a0ddc1bd068e06ea170c1e11f450b5e00f8896857b059c663429f80b6324214ac66b1e2d089633586c2841f17c41dd4101806204020f7c033070d074e19283f283830d6479b41b989f61fb20c0c2b5188505e623a8c4a82bb1774596414f86323be20a6c675049104ee33a8246826b140425c8392825707840c381c91e7a091208cc1a3034a06bc0d68f10822f19643044115858207f2089c53b0b4614e2080c5f705160692073c66f050e0912069c2f7055e1cc42d686e88173155439840b785e21c2439840b385ae0a3c3b140998b8a10141c2808388ca0fba031c2a10da900de0b3816900c6020c01b8113023202e404c80d30166163c2c98569146e02dc52082dd0e4a226c5bb816902da059c4be863b1fd628f205bc16702d2018c05c8099010600dc08c811301a602cc2b48a370c8223ac05b87050ba218940e540b7868616cc05b40d382ce05a4089811911d60d0c2d986eb1fa602de39885db145502ce0b3816900c602e404c80b3010600dc089816b02322714275816d12fa1d1c0ae80d3064e0c0451780e7016e2904392889d109a118431e8a3c816f02cc3a38063010600dc089811902ce05ac0b489c509d6034c19380b901320c0451780e7016e1f14195816d12fa057408a8a35022e0404516411780d2074a08ac6290395039e0b3816911d60d0c2d985410a7e14f45208a351472190c31186890e61034e0b3816900c602cc0418037022605ac08c89c509d605b44be874701a621c40738a2d05b2087405b85970a8214fc5208a350c3a195451e40b7913e059c0ae81690b421c9405b8a4081cf05a40b6816712fa057407385a108b6118451a86211479039e0b381690229034e0598063010600dc089816702d605a408c89c5054205b44be874702ba039c51680d3022b150429f8a410c5228d2069c06302d2059c0418037023205740598747022605b44be816b138a0a840738a2d09d6034c52081018c3e183c51e40e785b208743da40d38166018c04180370226059c0b581690232271415084eb02da25f43a3815d05ba1c943da889d044a08744268a3d145a116c3108a34817302cc0318083006e044c0b3816b02d204644e282a109d605b44be874702ba1bf42b58305017229042a082dd0e4a227444f884d0f6a116c230821d146a28f43108a2c817300dc18280830ad61bf405980630226059c0b5816902322714150816d12fa1d1c0ae80b90a7e28d430e8629147a28b411282d916c902e60318083006e044c08c80b7060a15ac37e80b302ce05ac0b489c509d61d1c0ae8898816f05a40b6816712fa116c2308a350c3a28f201bc08300c605b40b389cb0172043c4c480450106059c0b48063016e176c7d580b9021e240451580990ad623fc0b689890a8619dc05989cb09d61d1c050815d154e00dc22d871f109a145c28983d107ae221c66a8aab0da6199c14a85d10736330a01bc08300c602e4087816702d202dc2ed8fab120228ac04c856b0222150c33b80b31396059c5548aa711fe05b44c484eb0e8e02842dc85bd008600dc5488aff0202034c1e6888106ee3d3c2508aac817302dc7d580630106272c050816d02ce05a44c088ef1462045c022803714c602e429f853d0a0e299457f814f14d102e6041806302ce05a4518816d1302272c05b85db1f5623c45158099062215b433b80b3054213ac3a3815d0172034c4438889109a1ed422d846114ca) (ReplayFast.packedGroup 6 0x2ec050816f02e220941a981e3048206646a580b11a0503b615580ec838b054446e821d03c224520a8c0bb0792255c10f8223122a24440a881df0179054605981c3014205440cc8203104a09020a8c0b3038602ec0db880901db0a9412040b3924202cc10c821712ae054446e40b39242074405d80a102e203b446e81f5121a02240f987cb0fae02cc16082c706a603bc49582a5054e244402188e681df0a34063c17104e902ce490817103a203b446e81f5121a02240f987c90fba1dac09781650176028449b80ef11ea031c15f895d0e8a0b743dd828d01660d4a063c2f9038902ce49081d103ea24340b880ed11ba02240f987c90fba24dc07788f50f9a1dac0978165066a0a044958937057e25743a282dd01661eec4948293018e239a15fc56310ae0512140c92103a203b446e81f5121a02240b78171050223846a541f59242074407688dd03ea073211bc171051a09e422b41f583a202ec0508171059a0b04163835302b60a3413c858b1256253413a808d0fb21f340f941d1861e0c04186895f126e243416688c081db24840b880ed03e9054605d8a6e81db1dac43280bb01da3a32077c10d05b60afa076c44f08ea19544ab40bb84220d040ff80bb11ba08dc1188a7301da243453c88c10b16193a076ca73124205c418681f517da24540b787c90f7e03b447a82e503a103b648a816f028a158c4ae82e703a102ee0ff8921068208440b880ed122208bc11a891514e6255c05d890d01120c340f987cf02a203bc02e806500d223d44a184338ac20512076c1a703fe2484108816f02e2054c2198d4b03ae245453980bb121a3074076443383fe2484044890d092202ea0a9c031050a0672076c0ed0086168c47340bb83fe248419c8f2f1182056c4af85650b16161c219894d12a202ec47a40ed82ca05c4044830d03e6010c3e7876b11ce1e9c3dd8153052215cc49580ed12a1168e16f82e51252031c47a445784ea24aa219c5a3068207640a240bb88ae08440b78171011a0c3c0fa87cf0f9a05443ef88a5017610cc39c8065097e24540eb8d5294f729c46f04a79867208ac118815b14e70b340e246a78182076419542bd8b4a05c42c682bd0b0e257c4a886a714e529de3378f1c94e735a40578d1e8d4f22c435286a70d5a25644958b4d1792225e2f38a548ca30b3c16682b902de00140b88897028e3cbc46082bd1bc219444e58de91e7e17bc2f88de714e312fc446489782de05c444b803114e1225e0b78171112e29c66a58e8f117129be23a8e8c912f0b1c16080a11d3e225c5204a6d858e0b3c39f4a6b89f61b8204ec07f08d2027460c4a218ba62882534c5d30cb2299e317862b05f6156c3984a658b96298e1f8848f07261564530c4ed0d25297e2a884ed0af616fa52cca591ec1297602a83f707cd296e670840b0ace3c6252cc38919c2123a52bcf61070a13b47664a558baa20e2529c1cf1f4d294624c850c910b126444246fd888a1bf2526c3af035204da1e1c571078521ce02c887294970d643b045b186b616c23fac3590fe90eee00d83ba877b17ac1de4a45804a3d4a04fc365013d29062f98eb0822f174c08b47e180621f8251fc20d184528f60a880ba917b03fc45e4a3b86c6003a51cc01f1a7128de1b08ea4946b07fc1a94a338c36192a388c7290e2128c62ed8f328eab10f45b8402180421d52181c02d060528be5d98370945b108c611458f8b1e24fa286c8330ff2143222ac36308a928ae017849c910700bc4414a238e5218ca510c6590c0d285e25f89d0942b179c79249d382f202a24d9ce951d2220d44d98192934b12644d249d1803a3b3a000c3570b8600043af447d897e11f23c7c35700361e3a4e6c66f0bd20d424c0c51300b60d5c42c89810b51272e0b8816f1b150b0e0f282c3039527161fa863293731ccc7f949b78cb2182a4d9c1a7177d1db61ab876c9353079c20a862e934f1ca435047eb9ea61faa4c7c1f1184526263848632930b07845af49318b8620c4498498186d61d7a4bec83117ad24c643a851300b624c24b4c1e119ad25960f38c1092c338043098e1092930d5c4b4493b8a262b1c30449399a8e014467f493189722e2c1d5490f89322162480c4110a420fc247fc5131c791b7e5e9817a877b0ef436f860691f31c6c380476d80361db247bc05519e923c602c805519d123ae0ef8b5e9157145c1f347558eaa077c36148958f62204444a83709143006c685489f803a227a2a5c5db0a950f662ed85d31ce1000600087b110620f641ba46f78dee0dd244fc16f1111227622383aa913714bc1f8489980a633ba44bc27706a5224e3dc8194911b05c40b78ddc91130d5c3af488786ae3b82442c7b1106214362868374910710fc7bf8ef291031ec44188b5306e5182602d860890fb016c21387251f5121ce2138a6110d921c62ee85df1bd921be40c884690cf359c2f08d5c8e6b177439a48618bbe176c2e98e12909f176c2e98e46908708345f648298bbe20a2417c5db0ba639fa414c5d31c051fde2e98dc48fdb174c2ed8e788f8b007400d8d088f671dfc3d747a38bb6174c69b479d8ba6176c6e840738efa01ca3c7c053000d1e1e69385e51a191e062e98d1a8edb014c3b040938f06024a295c52b1e311d262978f188e470ebc39147358bb6174c7314727811e3a2a392c3591f85165e40288330b2d)) (q (ReplayFast.packedGroup 6 0x2c406382cd059e03b400181d10cea0b1c002815b027605bc0b88d4b058202842e08211029e07dc0ff835304f209140fc82ab055a00cc07c888d097213144398ddf07de33842048d03017a22ca0fbc6510c9d000e06382cd01da001409d816f02e20b3c6f489cb0162108c0fb8003087a379c4468221097213447778de0844304ec0b781710162031c07682cd13960b3c6f48005058e056c0fb80031bce039c14385ef0cde0b0405086cd01f2191c15688c50391087e14386cc8423314c26882870f4a039a0fbcbc3022614dc65f85af099e1132001c423014205bc0b8843d086e223477e8de10a3a16fc33a816f000605c4262848d0926128c2ca8dda800b083400241f58bde19320e8c1f5022500160e8813b01da031c16782cd016200ac056842302de00140b885c1089211144468bc30226377c33a848d07d212e44de41d182e205bc063813b059a272c16382c10572028400285c1028e04740158799101e074413c8353022a072411880a9084611141f48dde83a3031c16782cd016203b410681d1033a044c29a844503e5074606382c7058202840e481db0d71071616380a105560454467413b81da031c16382cd014204ec0ad8285040a00b41b685cb03922094300413b818e0b1c16080a10276048e0fd835304ee00c434681f9024504fe12c819c8277031c16382c101420a1401880f502a60ac409f40ed838a031c16382c10142072451a80ed027609e40ce41c581da04ec0ce80c7016215f42bf82c7058202840e1864f0466066209dc0c7016215f42bf82c7058204ec0e180a10c9e08cc35c413b84b2031c16382c1014211841a940ed81da078407681c5018e095c09d824501da028406382cf059a02c408983630b8e3b6c75b41c5818e03b409d82c7058202841a981d71dba098c0e8413b858e0b04050823902760a9409fc8c71db904ee2ef8b7e81670b1c16080a106520d4c13b82c705820284194835304ae048c16382c10142046400480b30b8e08f476d818b038606bc46740b381420b04163824504ae02ca076c0b10b0215ec1be817102de378406382cf059a02c408980b10af616042be85a7018e0b1c16080a102de05c4078888d01da08e407e80f900560ab43538d4b06a607fc45c40ed82e205bc06382cf1bd20b344e58c6118ba02c42bd85810afe169c16382c1057202842e080e71bce12fc77e848112122554493882b105a0c4443c888f0e0204ec07e827304f21ac41a9829b042203b209dc16f02e200ac6a586a701162362078c0330c05031e05880a102de05c40e680f101de087c0ff820b03560d4c0fb82871bce031c2be857b0d7e04ec1238de10396172c17d8f8914e20882063c0b1039a071407880ef02e205bc10f820b03fe02840d5835303ee0a1c6f3813f018e378435f813a818f272c375847702261afc0638423087a3bf444642218afe15ec4a989550de224d210fc1cd01e205bc0b880ef014237a479c8c9706360a8c101c0750e2903be0e6820301dd086612b8277048103c613182410636072c0eb80f083f309e415680f483ef1afc12040c78276325c06381f58a6a07ce2a983ee838b073419080a103fe072c66781ab84f2096412040f181423afc1a9825704f20902077c0a1050a00c40fd82490482172c7ab80ee818f04ec64b811281670ca41a940b1816602c4458802b1d6d02ee0e18184816702c410680b3050e248405981ab058e0b0406380b1010e02840b781711bce072405d83530462138c07881bd12a21e7c53d40bb82de05c414682a51222085405d81f683573efc05840c7850a02ce06380b2833b19d412240c784b2031c05880a10d7e07f20a4c2c70399031e05880c7055602840e682c7119d031e4958921060e021c0b781711222085414881f301771f2c3de81aa805b00b40ce40b3925602cc494828f018e1f643e680b1010e05c410681f9124102ce0588307041a2482058c0b1038a02cc12e8148816702c413181c5048202ec05082c706a602c405981c304ae177c76241d1830e171c12241c5817602cc18d80a1016205440ccc27906a505461608ebe82930b0412041298ac60512058c0b302de05c405882071a95048e2e5824481db05bc171867b04a902c607680b081df097c1a940ed840e02ca058c0ed016602ec05080ef121a048c49580b106a605241668ed1178223044a8858b12be253418586ad046e1ce409488a8829324ac0b78171049209043378673055e379c0e989590d52257a058c2c10246072c1608937067e24ac0b7817118c2317407680b10166028403a8f411251048e07680bb014209e41a982c11eee072c0f1812d016602ec5e082870b4e0af405f88dc81df03b405980bb014205bc0b88147025e272c0a480ef04f20d4c1608937021a23d417a82f905fa325c123895d1bd2171c378895f0c7a18b2077c147025e272c0b7817118c2317407680b1016602ec050892b02a20b0416781c306a6245414680ef02461eec16f82e705ca24a44ae88f504b6158c3984151925605bc0b88c6118ba028449b82411e7204346f488f505760bd41a9828d1d5e09d2076c0b302de05c419a82c706420c6c1018323126e04bc48689cb12be043447a8f39057e3bec6f440b1816605bc0b8815111ba087448a81c501da080c6a580b103ce340a076c15111ba088448880b3043a24540e181c501da) (ReplayFast.packedGroup 6 0x10f6764827a814f00ac0b6816709c610f4053463d9d2a097a313c01d02f912c625884808c0305b40b3899301162a4a247c359091d178e0b68169130629d44d580651665170e0b4816b095633122e0c42710da3a8c1f145b1881a19e22d4c0150352168e201817c883f126420f45958352064a2b5cbd1052515261dc87ee8a07004c12144b1800e20ca247c0070d6911862d5816702d216cc01b81270a65115e0b3816b08ad11762f98bdc807305b40b5803d007225ca22bc28701e910f60f887d4886720d400388048827109c41a440384861eba001c003174d054600181508003000c00043f380061e3a1edc0030ed90f5e00183da8737000c4444391800624c21bec0030a910db60018980869f000c4874335800621f218fc0031f850c760018e988623000c39243018006292a17fc0030ad50be6001845c85eb000c2d842e780060f5a171c0030ebd0b7600182fe85b7000c42c42bf80061d6a15ec00308050aee00185a8854f000c3b8429b80060e6a149c0030ead0a460018752851f000c3ac428b80061d72140c0030f1509ee0018eb484ef000c429427580063a4a132c0030b85097e00188548487000c3b040078006001a110c0030f2902960e781e10442029461483eb03ce189c310800306ae0fd400b825f04ca09743d7893f17aa069c13a82430a06241213ac003183624b45fa42658006005c1ab816d02ce029c0048ee10926330212fc003069205b40b38343069a0cec5f9892d1ede305a12ec0031291095e1d7822c84430d9c2de85b3179d02960f380370386073c3138629014a00ac1ab83f50442179c121cc07186208f6001892c844300dc1b185d106ce08f2052cf1906c6059c01b836707ea05b40528a3b047a0d441218f1d0441090e01b83631d96099c0638242844316e42f383490dce0d9c2de83cd006e08f4008842302d216cc0b580dd0d3a124c25b81bd09720e84110819106de1fc43f98e950efa0e441968c2484870d9c2dc816702d216cc0b584b701ba08e407a423d8b7205a42d9816b0cd208f433a8be6846f0b3c01b4233809225e210cc16d02ce0862116c00307e5088e001888684430ebc65e4219953a08644d0808f131508660b681670d29081608284b101b5080e25784b30b7d07ee337824483f308bc0df41f78bae18320efc4f712c507761fb86f683af1b9c62d84f70919068e0d182290349074627984f90919071627886d283670bdc398419f805603ea0ccc7070e7d062623181858842157c31641718bbe062203bc077086505be16481cc82a70a8c209415186ba1d820a4c65d197504be15187150d6e3c52091c27b04b20912077c7770f62013c45e837281770a2c7e440b381b2037c2ae8144814317ac2e8402d802a06a43a5817c800b082c51a400381de00140018501059e19cc38c80a1005a02cc121831f03961a7c0e640b3800a3c5401680050006140416786730e3202841918202805b001416786731f49001600180a102de001405980bb005a035c091819d029a0b1c0978149024605bc0018005016600b406b814d058e0b040ce80bb014207ec35c412f8be602ea091c2850175035e06b8d9b1b2614446c840d79e8a145c28a8e00805b02ec2f9802d017604ac00185011e3202cc06b8b7506f9035e1b180d706060d3a077c2c11d3500b605d812b005a172c077823f024600c40d241238006140478c8583016602ec095802d0b9603bc11f836d02b60b04050812281df03bc05d412b858e3cea016c0a1000614041f8812b1e32160c05d80b30c02054c15782a3055a09240978151005a3a240ad8f8a82a702ec0b880a106a607ec467815282e30b0435f8246825f13cc00185011e32160c05d80b3048a0924163802d02b604ba016c205038a00b20a8c73f0bee081c0a4c19f104a0722097c03101e904ae33a812a817702cc00280030a0202840b78171139637a428b85151bbe02ec6f0412b818e307c53040b380061404050812f016604ac0a8831d092201d47d3412b84b202ce16680030a0204b409780a104820c7424881cb044e0be40cc4005814222d40a4825703c200141528184800b07840a480b3000a095c001850102e206740768f19039218fc0c140b381660862002c14904ae0cfc002873103c2177c0ee81af030d00160a4866904ae078409581b500090526050814903a23c8416082c706a6075c19481dd0e6219a41328005036604aa0eec0030a0205c42af855b07e2031c07641d1814222d20a8c0030a0204bc16680a1048212440e5832100e90526050815103ae07741a982c702920c6c131824082a305440508183039208b4613835281db03b47228da30a2e38d2076c0ed0a2a14446d040ed91fe36aa063c675091d02ee33a8a62816317e453040038162031c16682cf01da000c05d813b1dae000c06382c7058202840e8835303ae0b3c05880b91dba00120e8c00301da031c16782c1059a02c412b81d10aaa02e429a85e303c23bb40ce41d1800602c406382cd059e03b405d8ed70277154c1f585368177000c07680c7059e0b1c16082cd016202840e8813b06a6095c0ce82a50176031c16382c1014204ec1a980b1059a0b3c07681d10006095c0ce82a70392077c2ab80d9004a000a09dc1f7018e000c0eb80b1059e0b0409d41f7915a000a09dc229045a001405c8182800b09942f181868007))))) (q (q (q (ReplayFast.packedGroup 6 0x20c40798501006e0b3c62c85110eaa3122079c8af09023132052c03902ce05ac05281ef006603d413980a7021a04e40798045139e238c085856a827305b40b4816b12fe01144e3410d82ce05ac01980f503de0d843f088af0b560d242d9834d036e06fc2f585d91e4a14d401b823f0ba103ce05281ef014e059c0b5803301ea09cc3f0834902da0d340798111130d03ce45785ab02da16cc085810f021a06543dc82431192338c46f40a7807222bc2d5816d02ce05a42d9816b008e01244b5896d021e04344bd8ce312e9029601c88af0b5605b40b381690b6605ac05280f3008e01244b5896d021e04344bd8975059e14d405387d318d1029e01c83af014d03ce3f08349069a03cc088c7d3036d03ce0528039115e16ac0b6816702d216cc079897f130e0434087899113320b3c29a86750fa631a41d78c770a163192079c03902ce05a40b58045138e273c08587d318d21a7c0798bf8814b00e43f0834902d20d340b58173035206dc0528c29027201144e3811113cd04e6614816d02d225fc0888998814b00e40d4834d0fc20d240b981b702da04e402288bf014904e60b588e3014b090c05240f382ce05ac34a40a58b7216ac0b3816b0f5e1ee40ca819304e607c40e481cf02ee092c073819d1f1500e609c834d0fc20d243e981b7007222bc0b680f3010e3e5411c8bfd1906029463480af035222fc11d4239915e03cc0438f950fa61f841a4816706860d3419d816b03de00cc07a827304722dbc5fa8bf106ba06a400a856a86df0d7411dc04d0ee60a4211cc0f3015e004c0b3816b006603d413980f7097207bc11c88af010e3e543e987e106de08ec646835d051612c476482378a0208dc35c423b835208ea1b7c16b02ce00cc07b84b903de31cc25885010a2a00dc1678c7e84773bc40ca423981e61f4c01c87e1115e059c0b58c3f188a2fbc3668c3d006602bc0d480f5009a09cc3bb889281e700e44578239188a03cc60a42398fc200e42dc85ab02da059c0b582390056138c22b80f701ea07c413980f317fa320c26b85c31d16328c1ed87b881e700ac1b080f284731f4c01c87e1115e059c0b58c251f2a2fac60d8c1703de00cc00981a9185603d40a88273112503ce079800e8433015c0a8419180ae145425840f382ce05ac01980f501ee07bc1b0816d0b7a16cc7ae84e307320e840c88f7f08c208fc0e185e30ba20dfc21040a597fa0064634403986de029435b816702d600e413980f909720e5440285b90b563e2c1888015002e029e3e985c318c902960b3816b007209cc07a802b00121adc2dc85ab1f161f8460d80a7198100e63f08039014a3dac60d40a58fc200e43e98c5f002a0dbc02b80a50972123a052c0390fc2195464685c30fa60e2c2de85b9078a0d341a481b70d6e3e7465f8689092612b412586e50d3a196430840398caa059c0b5803909723e7407b802b014a30ac65f80a789261a24125867a814b00e425c8655014a029c2e18cd0814f05ac0b380f91f3a142c11d8688814b00e425c80a7100a20d4213816b02ce03e47ce838b0b7216f41e284230fc20d241a687d30d1206dc11c8601039606a46378c65014a0fba053c16b02ce03e47ce8ef50ca100e632a838b0b7216f41ca8137100a06a477a8e8b0072029c07983c50b86191a079c16d02ce26c40448aba814f029c3468c2a8073029c35b838b0b7216ac26b868d0b720e2c2d586b709ae0e544028ef51d1607c409b80a706de0d642de8057007203cc2e183c50432188c51d8011000d00e61ac8039000d1a560158f8d014d194674581f10d4e07321b7c655115e313433a836502ce05ac3668651097203e407b8cbf04e600ac2498c150d2a1ee440187b1106a108c2138c4907de0fd41b78a4f18811a563f088af187e1a540ca46518ca222bc3f08c3f0caa313433a8365026e1a560d48c51171a30f2328c8af0fc230fc0538c150d6e0e543fd87a90ee61b3432a8c4d0b720d240b3816b04e6067407a824b001219445f780af009a069c0d48c51187a3e443728116814f059c0b5802b1ec6029a32ac6b707161f8445785b90b5605b40b3816902d611dc26b8f8b01ee09cc0158655187e30543668c57097e2d9c09b880503523bd461e8e8b0ffa21747ca87f48cab05ac0b385b9071616ac35b847709ae03dc0158f8b04e60d643f086bf097e195464c80570d860a4c3fa8e9108463a2c4c786948d8705b40b48013002a303c3fe8c7c8d7f05ac0b385b9071616ac35b847709ae03dc0158f8b04e61f841ca8801100a3b243f28ef50d7e19cc1678f1510c607c47458c988d6f059c10886b7100a115c01588af069205b40b48343069a0cec3618b6d18560c44009801516de1ff463946c382ce08440b5828701f212e43378249059e1adc4008ec90d721fec3d48e95100a115c015800901ce092c1ac88af0d7e1b343288f950525194636688af02da05a43fe86c3187a073c32846cd915e05b40b48013002a2fbc3fe8c3c8d7f05b40b48f4b18760c44009801518261ff463f46b98fc222bc61f8c8d1e96327235bc167050e05ac59f80f88d3f0d6434f81928d6b144c25846a784721a2234fce9105251a7665e8c95195a150463b4695997a336c25f8cd08d1b1f4c2e18c17149a308233dc7d30b86305c2a08c208cab30e425f8c248ca306a40bb44b186ba12c2323c7d318e5) (q (ReplayFast.packedGroup 6 0x185e22c85638a8a1c0a29fc2df02ea250228cc54509c2211c40c851884670b7c3e34047808e08cc4d74047808e010c50e41818a7e06043358616830314fc06986170cc606042b1833f05fa1a2437445638302034c398855b0ac6037230bc6170ba114fe30b853f0dc61a1c2e8453f8c2e0cfc2e886870dc216b433987308a7b14f429f8545163d14f6588853d161920962b8874306161ab465a8f12901f015415d48098832105c19d4405880a0cea3fec6650bb6269a3fac235036d1fc61ae82768fd7014411047118cca1c42366c523042110d61ac8264846f179c36641a5886a08da058c4830161068e0d181a51eae1bb23f3c5d7006d16fe1e982e2887310e41f743a78bae0ea41d386510bae16fa2a8c551067516ae2eb85aa8fc319d401b47df8ce200da3eecf610fb7171c24646018c26180221dc44708751f6630984270c011f5e13380e68fab092c7ac47d384ce3d623e7c49906f91f361318f5a8f970f24060846f0c5d1a5621380590d2a0e222dac5b51e9907ce02c880310220c04008842e814716043e585350226028c0f947cb8b022f02049c051015e024c14947c98ce60a8a261c393091a0eac7dc857d0aa23c7c19d433384360b7c199415385d6054a19cc7e71e061302114c229068e0ce426147bd86ba0a4a2dfc5830b7d02861b080a085470b3c123c247054609223ddcbed135218fc5e545ab94522a241dc85830ef10c6e00484ab1e16171c1f88f6106ee16ac24540e98cd20d7c01380df01d20912151c2a3063607323d9c6130a2e0aea141c283058e09023d3c025148a062c0c6822f047d1d563aa81928f3700947c8479983c2332a3cac5f10ebe3e241db878f89a60cea3c5c40d11f51de601383851ec2118c10147719eaa06323b6c10507991dae3bc804e8ec30ebc6dd475f80660e9a3aec8030f621d6e5178834813b002404e4239899e08e23accbc701b51d5e1fb82ba8eab0234026409d827a027211cc5c7072600cc11c47418afa00243a08383071211942e3844d091a14741a64211837a02c406340cf819e3cbc1084569848e3e9403a42d18ce60b440978568845708ac23941b3817206cc17e80e08ea70ac40db40bf845602fa3a5c3230e7d12a6253886b0b8e12a23a4c5d70a923b047b6800905662894514468d8e5a1a323a2c3cb07011ce618984608e4b0bc411f460b8b921734305860704521c56159823e87cb199c1f2470389c20da47a846f987821fba37bc059057d1bc6015849c86830cfc1a046e58ab211ac19d417188de05c2302c4ff056a1b920ccc319033109560ba8254837318140dc86e70cc61bbe2ed86a086830d0417b82fb1d8a06da376c2eb062a08fa369c51105750e86122866f14d9081e10381cd0be6290418983a08d9b19643244349949e17747e083490b6114be3a4834b0a5e0b4c37c439d873a11941e546cb87de0d241f846c786b218f45b346c38012128c27e81d10b8e3d8235fc70304f51ae62f385d3136d1ade27d846506751a9e0aa80f48d3f2c742a28b0e8d3b0d6c12f8e9507ae0f5441a469587ea0a9a21dc43b06751a4e22883d108611a3632c862a8d1313dc06e4037804e12ac01b467b8fb615a4166849104b20c6e0e5831b00e91956015815501ed194623183bf0709191e24686ef0725188e1b2879a8c1f0cfc15580b28c0713b426b46018a220afa2f1c427131900de01b848c8b87064c77583968b83002c2e84037806e2962002c037000916fe01b8a56840700dc10140b1806e02c22dec0370d2516e601b8a64825f00dc09745b3806e297a0a9c03702a503c601b80f08b5700dc52d459b806e1faa2bcc0370c1d15de01b8cb28ad700dc2bc4409806e10222b3c0370c05046601b8118822b00dc08a451f806e22d20f4c03703d10b8601b82e083fb00dc0fe44c3806e233a256c0371db9118601b88c688af00dc77941a1806e06821d0c03717c901d601b807486ff00dc28f4353806e1b1a1a6c0370acd0d2601b8c0c868700dc7c3433b806e16fa11fc03706a508ee7bc84990ded08e601b85c5075615f47dc848d098615da11bc40507dd07be20685dd0012293c365838482ef00dc20686530012180a0b8c0791f8905b61ab837502d73a8413b41698f660cb20b3c4271f2500fe1af803e829b14441f3413986be3af2088c0b70c59042e25c822081e7186c2e840eb80a612c2055c5db1445029e21180aa814b11fc41a849315a5010651981c8807f17742e8403b83c205c201cc2cf029900de01d87e1115e00dc61f8039007e029a01cc7e1115e00ec01b8c3f02da05a43e98c5f007e32341ae80391902009c66086890926092c17c817d19121ebc2cd8f9b1f2a054201cc03b006e1f8401f8c8d007222bc61f816702d60ebc6418361006603dc24e84b917ea014c1f984b1106608da01fc0390fc207bc2e18c83075e320201dc0390fc20d240b6834d02d600fc01d8041022225ba01bc8af014a03ac01b81a90fa630f2075c039115e19d40f78f730dd900de0528039115e16e42d5816702d6042c6228f73188231441af85d7006e03cc7c5866f01d5043602c85c081e722bc6268273050e065462b87b9097e20c407940378bae0d7c4578c4d0b7216ac0b3816b0a0200dc1678c590a2231244e685e71e6208fc7c5410b915e313401c83ad02ce05ac01980f701ea12e413981950f72) (ReplayFast.packedGroup 6 0xb1c091823e887b3ec41f88411067510ce2fc84f508860cea10ec4410675017e02f821d023d10b669f805b1ac1100600c8cea87230d741c842358a2208d21e2c51d0675068e0d18248842b15f416582150aa60fac42842d9804a176413187cd033607ec16c818c86131b642ea85e90612183423883c487af009c59e41b38aaa06ca1e4c4990bc50f0e1b18720877b0d64219425584aa06721d3c05b0f65095e00b82568127004c04943a18c261b4a19ec3a104810cce1ac8502808f15bc023432980b622aa10fc66f043d0c962e9868c81d312d407442078c76081a191c36312890a36012828c861f177c3cc42e185c228ea185c5d70ca10c1e2ee8eba860b0d8c53b42ff803a0dca17cc5f115150b9e2f38a20827715f409d42df8baa0ef216cc2a50e710b2e27a86e4856b155435542af86b60b9a154c35907ad0a661ad82fe852f0d6c17c428d8652166a12ac02b197e3cbc3d2424f9de2064a035c5eb00d509362f8854e846b10f4240421b8b06161432441539bfa170c6f240638542018a090c37f165101165828997008a2782055c581062e04940ad407d8ffa01f433285db0e521a6c15782f303b608fc1658713039a0c8c03a407d8cca176c394869b015618b4236821b06c6002c1b0835f06ca08d40a9824d0b1a093c38b872b08420cec29984ff0caa048403e865d0f95093e0a980ab04360d8c1b2824d064a176c394862d0cca1a6c3fe82af05d6197411f424d8e52199438987110aa61604092853282a719942ed87290d3602ac316846d04360d841b28235001a1ff4394866501fa03dc27f824d0e2619740a9424d8d7a19645e4423589e208cc38886bb0ecd08ce2a9857b0675086e51885db0e5218b431c81c8842b154c2be8f4680c7018c275865683df2afc21a412f8a4e0cea01cc039025e164a0ebc2cd092215a40e541d586ae10ca0e0c25b04c208fa05fc92311be11bc05f4187881a17742d884f5071106062ee840d149e0cbc0bac86b14861194101416383de159a069c5df0041030e10681c902e202a2046c2730fa9021e2f583b90bae181c1de86dd09ee1d22035c3b9074d01261ac82e2808715140214047871a114c216404388b20da41fe403d808600f400581df007a0d7c005804306ca011c06f80e70569011e347855b096d010e01e85cf055e034c34886e30dd213c402186bd0e0e0922021c5cf0b9a087a01ec1810b8a17bc37185bb046a1c0c0eb8c050c6e187430f86350c7217c42f98381030e00f402482b50086086c10a89ea808716ec37182b5008628144fc8a07140227ac50184e1052e1d0c22c83690a8a15d429f8cab0a320c2c182806b13f627f44e482a91811010e2dd86e3056a021c649804702ea27c402189f4808f283c0238a0a810f37c41d78dfa808f11641b48df11956010c0ba8a11141a1d0c2ba851900ba01a406189708087151422c84e113da27dc4f982970e860c3c2ba8617049e1f1a01ec2350b8a17bc371861f030e1c0c2dd861d070217c431c86350c6e075c15a871b007a2d6c5048b41124a2d745978b5916ae13940b1829d042a0c3c3a184510aea15143f487c7108e213440b82d91046229c39b8043134605e41e4805d010e100434983d3156e09d201ec08d007a070410d80468383010c4cf404785be05d46f88163052e011c021823309ca26d44d089ad1356126c3a1830f08a215d43e3403d82f201745e581c103aa086c01e41d582c60a5c59b8b39166a2ccc272874308a215d42a280cc807b0a5c16f817503aa1f0c3e0881b049a2e8c5d08b9f08a2151401e840107aa16fa126c1630e861d8c1878b4b168e2d24272854508a215d4426408d852e27fc4f78a1f1436286410a830f05be05d43a1808d12ee05e402e81d50f7e31d47b2408d88a2085414b8165011a01a451e833284670a5c02189b51342267c3a1830f05be09520ebc5ef056a16ec11a87030d1213a437185cb0b8a18dc30e861f0c6a18e42f88381030e0a342d685a509e20c1c1198b0d1642278c5758af7162a2b7c58e84590e860c3c2b8821305320e3416f87b507861a1c454882715fa14f439b842d05521bac1e781d70a6108ce15a85bb060e13a4371823315e62b9c4ef8adb16262c3c14c821305be1d0c18785090da20cf2119c4590a8a09342508b2515c22bb457c8b170e860c3c2ba82328943151422c84a1071a2b7458d8ae915ea0b7c10982990d0d12861b48e56849b15141b4845913b227844ea89e913ae27942ba821305be1d0c187838d108a1f1c6f58837049a1282183c16313c2278c4ef89e506d20e34650428d856a16ec27486e30dce1b845e4828d0cee1cb419d881908b2158c183815f02c616644e789db13c627a42c38369104a27922b1c74316420da4657430788b2159427485630aca0c1c5908aeb15ee2b7c16f82130d3e1f1a274c4e109d2278a34fc5450a7a2bf42bd83c30d3d20662b28307161a2bcc57389df16162b6c57d8b1309c2058c229821305be0f0c3a187c7161e15ec29e470389f617c41e54235846a17cc38146898d12187458146898bde0ad44ee85bb160e13940b186e30a8a18dc30f86350c721a222ddc68f0b751b8e15786910dc50ad627f82b50dcd1c0e15981be8d132b645828b0915ca2bc44ee857508a21d0c187823384260a6411946878e860c3c2b887c6860f2b8c185830715dd))) (q (q (ReplayFast.packedGroup 6 0x82479781bd0a4632fc165808b06ae0d741ac891d123e23f448b857309b6114c260883b0d460eca099c0ab1e3102a601580a88117083404540bf8cea091a045c043089e03c4045881d197d022e1f5844f0116148c78c408b87d6113c1048bc1011611bc320408b87d62f2c02183eb081a0d5c07883591ada022c227852b1cb208246d68ca5194207c41ae8d23015e233446a845303ea141c09980bf116e155c3f18eb888af201c410444f86ae0d74206835901e23952045c8db1296022c485441b8956122a1f5c44101e20fac021835706ba0d642068e550836146a21cc3c10ef1106e252848a880b184472b43c39dee0f0a152c675048e0a9416083b5858e118425643859dee1cfa1c0c5d70fc108ce253841a8237046c07041a5803e28da0bbc40b0809052e2088407046616f2021c04301e2052c0218357099e0f620a5c04309da052c20c84170f1d052e2ee886b008617740138385076a0ee40a5835b06ba080c2648e76829705dc0d285b31f8102c62bd858307d9010e1ad835906ba010c734808386ae060472a404386b60d5c1ac856b0106328465280b10b5e113c7d684071b5a10e46b683ef07e2119423384690912120c4058d2308ae0e042b88f2b015e234445d88d7119a22dc2a6814b09c221bc02145719266232403388ee87030ae412340b18ad613b41e280b1082216f2058c56b09da0f141f8408389da103404183c507da160c254833a810710342ee80b101060e022b5c35706b20d6c72985dd09da132c255880910d513b627784ed0ad6009c42d456b898e0d5c1ae8359098a39522b4c029061d0af615e89c10d8d159e0f0888a872717743ef437f8ce20cec1bf84cb0725158e60184cf0b963e22296c52d0b71100e00a84028aab014425845098a12388a0a4c14916c1152e00e88a08a871764010453f8b4a15ec1e683a2878b148c1e2451b8822101c19d416b86ae05ac1b8450d802600546824509835237c20d7c1a90c4d06b600b837082c306b40d7823e821f05842a187e9107e043c2b6851a89f313e407d422f845e1c52281c2c7047d056647d8fed088a154c3c880ad02b214d21a8c239099e21a404f83510c8d134625f886c88af051417e81e50c610f661ae835b1cb5075671485111c41071602b8ce88347016c02c8ce48343071436240418082075204ec61305010106268809d0082174c22b81a10932068c69d83d906fa34c222bc2390081068e16784568083068c02044d18ba6142222ac499142d0cc62e388030f6214fc1ca4303858209265ff823e819f0a1c3644041849202743c085d30bba349c00e80411a62033c0d08499052e1152067c5d3008234c42e985dd1a4e115401c854b1a7501062e985dd1a4e007469584d106621b34181856b0b8a033c36b873f06021ee474581f100810cc604e81a109320074286801d066113462e98503060633c2124c78104e6171c122824b0ba617746958d270aaa092465f84930a81092626884cb0b8e09cc124824505d60b1c53685c504b208fc32e81ff0c9515562e985dd1a4e34ac13985c7048a092c04e81a1093215022a5c05b0c26227a181c4450605151e1ad8059048514fe25c8b8f05fd14f602c8427077903a613380e88a670ebc4d24531859a3efa28cc4bf086a20c47a545098bba349a281c05708a913fe213848489d712fc2cb44e9804e12ac34a44578b8e091a1ecc3d908ab075c67f43d987b217144418cf106ae015c12187b90f5e07542b380350b22346a1ecc015002e1e1a181c5c5041a072430d864c83ab17242e385c50ba62f7468641a18ba634ca04ec8610e6a00740d0854b06060f6404e87ed00b2109c1d781d4860700cc2e48303093a1e8a181c7350342152c430801d06ae0c0c427800309e10c0e04e87ed0e6a0fdc2bc83d9013a1fb40d0854b00b2218439a801d06ae109c16e8223000e0c0c409882f071b11e41f1430380b2171c16e8b91044506860d08303109d06860d083d9005e02743f685c9001e007c3d1805509fe21820d0c4e90e6a0ebc04e87ed10c200741ab88050ff23e7c140409d90c21cd400e8357013a0a4414981a10f523a4427541a18342140c018884e83431cd4430801d071a1fe440281a108aa0f620d0c73510c200742e4849d0f4602bc1ab809d05261e0c14887a90b8a115c0d08423109e163c04a41a18606152c04e85c9006a15dc0d0842303e2127404a80af0f45140e430809d09ff1cd400e835705220a4c3d48e910b2113c63d787b90b2102761c687f9100a1cd443085c5013a1e7402b84f0813b1cd4430838d0ff220142e2809d0f460144278c54b11060f641d7874f17661c7204ec38d0ff2218439a801d0b92127404e83f506e20ebc01983d8813b172404e83ee8807100c49f4455875e1d6a1c6c8611db23bd41c684ff0a961154278801f0f4513fe4308735003a0d5c2818fa710c21cd400e84fe8a070c7c3ce44ff86ae001c02881e70f45068e0188285034513c64308735003a0d5c278800689d33bd476c84e910c113c677a8ed910c20144275c54b09d30c0c1c6c591109d075e2e386d703ad068e2e385c50346091219cc5f107450c5618a8724815b00ac05642ab85561bb203cc0790ed101d6156807483eb15bc1c684db0671053e0fa814e854b0a94155819c8943176c35086330926151a24dc5d316e5027604e849c88db) (ReplayFast.packedGroup 6 0x7de3118da2818f124c28080c680030004157822307c209420fac6cf05cd056e0d3815a836319642e9870d0e123b1c7f940e583ce262442b40c58352039201ac03512d2031201ac03503ea031205dc4b500f900d601a80bb1b8900d66e48035050a03120adc3ad0d7100d66d780351b2103ee07a8ed101f500d60d881a7003a0d3401a8db7097e0ebc0ad89d10ff6123c24987730f523a84026804f0c4e0dc403080ff0496167c67d4035818a00d452041b19b8a03142f68fc8820309c45af84b5093d02ee06285f701760404073825303620aaa0e9c4bf057906d6011841d1375066e21a880302b712fc4a341498ace00ec06cc1e10291031606c866f1b8a03647c080c481b303646e280c50bca066c0da826305061e9a035c03300d504de08a82c70605036606c8dc481f329ac59340d99b2203146d081a9069a37240c18db7097e03641398279032a04dc3db83ad0fca1ac436785e703ed03666e48d91018a009c0748dc7030636dc0fd824b069a00546d081a9048a090464285cb05b2037c06c84af178a026c17e80f903a60c5c0ad858b046d0bf61a684770c061d9c2c1823685b303fc302810303ee0eb43b58b6683ef175c0fb87f50c0d07ee021834d097e03142eb80151b4206a41af817d0f561ebc3d687a91d2a20c4425827716ce0eb43f78493142a11ec34286f31b95060e01985aa81cb010c3c940c5818a36bc6d080e51b8e060c6c882d91b89060e14381a9069a126433781fb049606bc20f87af0f5a36dc418884b0bea1a0c3678bfb0d9103963eb80c59b4237246d780c51b220d340728dc71b8a0a846db8033041e19642a181e11e12060c2af8420854312fc29940e5818a26146c840c583520d3400b80c51b8e12646e282cb1b6e0a8436f8195039e1ee43d880e507ea126a165c3af08a90a8613982fd0b9e172c0d48dc5002e00cc165879f054203f44608bc11fe50b2e6e28659069a12e426982cb0496090419e82c10c923fcc1cc80050d720acc17342fd8fee06a41a684991b8a0d4c125824504e606543dc87b105fe0bf21a9c34d093237142a082fd814236da062c66905fa03146db42fd869a12fc17e4351808606a412f82771d221ea40ca808d035d0bfe1d782fe860f010c183434d9b8a370c19cc3650cea3d22186c9470d3206ba183c63d128d0bf652682730fa50bee267803309850b561dc83d68597010c0be87af0f5a1ea43fb8831109609dc5fb8b690de617443398dca854b175405041d585ce08dc36786ae81e724bc25840a98c261444407408b83aa387a023cbdf00870d6c1ab804706b202a472985f106b60d5c02383590152394c019835b06ae011c1ac80a91ca6022c02183ab07523ee465f81bd01e615f42a842a1888e3e3a045c35b008e0d741ac8e6906ae022c1ec41298f523bd42c8408385fa04a2023c04701e20d641ae8082843b18fc318404781e2011a05fc3ed00f310dc10e406788ce293a023c04707de0fc428e81750542011c1f8835706b202fc15a80670c56174c72b4067808e0fbc7718047017e16dc1ab835907e2147403c81e503ce070c6918145123223b4033817911850a8602183e482eb009c0ba4085804602120bac17509560d341c142158bba0c1c7e082150c5d08e6317862b042b0bec05c4213899e05d601384ab0fb60e2203cc0a900f207c40ba41d18b4e14fa0bac35706b612441ae8e5b06b2394c2f8867506a101e6054807881e713d42778cbe80f30d741ab80f106b2395402381f106aa05d433a83ef03920a9409784f509ee01e431b80f282eb010c1ae835701e20d6465f8e5481530604054415f8a3a12a2097c3ef07e210dc1e240a9808e04bc42080a906b60d641ae84ab1cd104be1ad80a906b239aa054c08b0be202a409784c9113904be2f880a9008e010c1d5823902e902a602380090956194a045c15f01e20d6c1ae8e76808f011c1ad835d06b2022c734812f0152057e02185eb0772153a097c35b008e0d7473b808b83a2057c0548043042a022c2358377076e04bc24541d1808602a40e8841a83eb00c409c41d180860d6c02383590152057c293821306a60f04735415f8152011c1aa815f008607d41508379083607443ef85530a6e16942bf823707950a8602182158152084e01384ab0fb907d602180a9008e0d542d785a7083612ac7b841d1883612ac2a9857d1ee1057e05484cf0066057c43483a50b960ddc246415f899e09341bb8215091502a61ab804706b602a4231835d1cb6010c045842106b2394c0198355093902a60af80a906b60d5c023804306b2394c1ae8e5b006621a407b83a50bd61db20afc043008e0d5c1ad835d1cb60d64729803310d2158c1d285cb0b020b2c24640a986b60d5c023804306b2394c2358338811f00ac3d0408b8aa6156424540898bba1f82023c04307d6113c0de8cbf008e022c054846f094a0f1203cc35706b2101203bc02f0749011e2278043037a148c65f82cb081a0fac1ab8359008e35b41d185eb1add011e0fa804307d6113c1048f2f037a148c65f82cb0cea0d741ac80471296241c49e857302be0c3404484db11aa11bc03c83c51226074427b821311ca253c3a382a1098220f43da82d505ca01dc479404783ea010c1f5844f04123cbc0de8523197e0b2c047890b1206114c26d835b06ae0d640238457076507d602183eb089e)) (q (ReplayFast.packedGroup 6 0x81e56b843483ef3b2410f41d587ee203a006c00d01c700c410340c584ea068204ec423075a0752006c035013a003403181f7018a016402a80e31a7d03166d5808d8a22184c1d083f5004e03143294063813a367401a800d1b56184c04681f708ee14440898063069e369a031cd8b1b3a369411d86d91b5614447db82e31b4a1b644ad86a500c623a4082875306110b8e61b8bfe847736ac2888da5003a184c1b082fd1b4e08ec17183f700b20baa17ec3610cc63cc2175cd3f145633d2171c49905c507de04e8da5011a0a3c6d140b791020682006c09d1b4a02346c580b7006a00740fb800d03f6369a006c66b0baa003205bc0b71b390af61af85e112890a4620e8fb285033a540be426187d220341214253805604e204ec08d013a0746337803e816f175c1af8f34813b02746d9808d0cde02740e887c9006a098414882fd0c26144412980b705721ccc140429188ee00d46cd80d7057a365a130c7d7011902763e4808d006a02746da861305223632067c4b9019d02763e481d1013a023212dc613013d0276130803504b6174c33782fd0c26039c12982eb0fe21ea404e866108d90bf600e81fb1bad0b8e11e8ee484c311dc01a80d704c10b5602c87d884c3366c309834f1b2e096e36c811701ce094c130825b076908f6764823c83a302340e88db3051e36c2149cea1036907463e4808d006a0a4c6e687c9011a00d41b2866d0ba207446ca8dd30c2636ec0d0876106610a4e1478d93051e373c30982918cde0aaa147c3651f050746266866d1fde191c0e8848c84c704a43dc41d183a22f0a04ec24b04c632ea021c04301390a2e0218402850f010c2d14285808626fa049c04301250a0602186be8007010c001427b80860c7a13bc043063909d6021838684cb010c149425f80860a42121c043051d08f6021828a8443010c140421f808609ea0dac04304ed06c602182748343010c132417d8086097a094c0430485001e02180068143010c11e400d8b823cc4162800d0cd6174c050873b0cb208dc7f9820d041616d47be860a816f039c14381a1043d027e02182e2811b02dc6d280b71b52023401a809f1b4604a46d5861302fa0bf46cf417d80860ee4309827b06fa3b24249831700121522094cda91b1600542eb81831b3e12fc4e181b5036233d47df80551a7e109c110409f808602dc6c58015011a175c01a809f1b56184c0be8d9f086a04a4171417d85aa0232094c1f300aa10b4071c09b19e9027e04f808c816f02341af8035069a02dc6ec8d990c26009c0218265002a151c74e8d48818b124c16d40b7816e04a4046834d01c603a40dd8043002a06a423b8113006a374c309809d0a22031476c8273060605f2094c0e3016e0d340468035050a04a21a9c5d703a504a602181a9002a04a4309809d018a3b640be824b008609cc309827b1d92144412082b90d7e1ab45eb4129830637041a883ad16ce1fec094880486a3009c3f782e70d7212bc2924285850a0232071c08d069a038c6e68213842619d401384ab1e1632fc26284cb0a6e16bc60f83cb0705084e33a821309563c2c60f8cbf099214da142c5e106be20e2119c0ff0eee013a071c03501c6184c0c183811b72175c02182651022097c74a835f004e10bc74e8d4481c7175c3f08dce816f0d3404680b71b2a00d40748d9b0cb2021c6c7848509fe08ca043cf6d01c6021c29240b79b2a00d41a6808d0bae364c6cd861306be0d4479880b719e60154255802707ae3ecc2a483ad07ea363c5e6838f0467108c14240b7883a08cc0f38857016e18ca1a8c5d706be1e121a6c08d0ce600fa19ec35f004e284a186c0430b510aae02182811db206a400a80c5090e05f2142ca3f1a79027e2eb809e811b00d43e4808d1b1a36741428db31b6a144430987f10f52010c0d48015018a1dbc0be827303e2092c12082b913721afa142c08d1b660a146d8408d8f9200d4155808d1b320c346df8da91bb2184c3f88ea1003a0ebc1a8874d1ba90c3600e8dd900861444309826510222974680801f0a8e28dc6a4408d8f920aac23b8035011a36ac0768613046a367c1b0834f0196369a17ec4bf12fa10d2111c23718463e2410d874a811b0bf43e482ab08ee044c01a8223067a00d404680430a22184c13d823504ca204452e88910fe23a8467c85110c2600742e9830d03ce215c6de8143058208ec39889c4846b010c3098234861b19a467c8fe704ce079c15c88f9094102366e084bf05962934186808d1bad088e17e87c9055611dc089803504460cf66e986130a221fc43d4833c862f0c5c1d4433d808606a40628351035e06ec13983038496090415c86bf0d521ab459388d31645088e01a830304450c5e25c8bd68607010c04e8ef50c261fc43d4859084470d841118a551bad088e111803485fb010c3e482ab08ee00d46cd80d70c260bf46c78235897e08d217ecd9b06c20af46cb80cb8cd2032a15ec613069d0aae1558da505560a146d142ab8f9200d415582bd1b260b646e742bd8f920af419c803505fa09cc06242bd86723652155c7c9055637346ca8035057a0bf63098dd2857b010c1408ed9033a092c0d742ab80861f2401a82ab06720af46e742d980860af604e8ef51db21642157c0430bf50aae6c9828586ca1e32131c1cf0ec909461fb880f17320e7a111c499003a00020fdc4990001) (ReplayFast.packedGroup 6 0xd4418d83ad1a122d9c27a80511d2a1ef21c3c42700b20e1c70786011c350e1e1c3896109a212fc4008ec910ea133419845819c1613fc70b457b9c1a13fc70c42158cb2085209ac089026a0bec1e7857a826b04d42c082fb0ce20d947a48dfa8b0304d417d8df71bd637fc309805904b904d601c8134870b308c7f984410709044632c85c710ae079c4b281108af3109c17e413585f60d9433a81350af219d41b286131e92385a09ac2fb026a15ee19c83048af33d2418241358cea04d22bbc0531a8115d6402887f013902fe0138187017d15ce02b805119ed081e00382068ae313040d040bf881a194c24980be8637008c20e8a690ca5081e402831a826b109c02c8207026a0afa193c65f064d027625f8bab013a2d9a2b6c059084e15ae288861304c1159e1d58a508ac710341c044ab89560a422afc4270622204c14b851309260f8c385853c8aaf109c14f455186ca337a107c20f0309153e0408e5287c304a42a383e08a93015c12187970a2a09ec08d84b08a87092c077454189fa0f2a29fc5110c26130a1dcc051077114e63dd85db056902fe23f84b30a0202fa29ac43b0f290ee605783b88a670fd4050452f9be2006c686452b827200241a4452780a2015c67c4525800e13aa1d1c3af0746095a291c41d0fa1147602d82da8577144415d450d8a260baa221c5350b4e110c5d7427b84f614e2251c05501e511a62e5867a816f17ac05b408f811e1e4219bc7e70425070619b81c082ef05dc10942098412128c2db432b88d20caa230c05908c10d1e18884ea83830d1c13c81c08a0f3dec18244f78cd219ea27ac0131a110206011841d02ba079c0408bec89df015400982608667014419944ed80a6001a270c017075e05f474a8395172211920e0c1c11eb1136e24c84648947108c1fa8722812b3c6c04a43878bba07ca1c0c4ab1f650c161828dfa865f0b3442b4305860a380a090c4a302410ad615a8856860b1f241828e16863720cc1c0430584220d8c182866901d219ec7f885db0f76382c6f88d0d1b2a385400d805306350c16108832f060a171c0eb8247056a01047058df11c260e1c6ca4305860a382c6f88e13099f0a8470a44cd859a124416181ab00090cbe10887c90bba0854527832f0c7e1242124c005049104be28d812e865f10347e0832f0a6a16b42d785f90e890ffe1d780170eb90ad65e5841517da3fa40f382b504390e0e33783828637145417541778956009c09c831b02be1d0429183ff07de1d643618176842319d410885a1078a101c097408f975a023a265c51b07dd0e760048a4f030e0e742d84175881e05d41ff44c9875e005c3ae81a08723144c1c885c50575130e02c80f381e609821e0c0550781130602d8150895f2fb468541858cb2061424d449d893a346218bc317001912b60fe81cc8953006c00044a780363ba2252c1a100360fdc44a44038036100a0b6c01d0036340a063c3f7003605b4063880e8943341402a8dec893f308c3a5823683bb006c0ee43f387e6204a1d3c3f7074d122600b8df4890b1f1469280191bd9120e00a8de888fb376c00c8d1288f700546fa4473802e004c68941f9802a07e2200cd4b003a35721d4c3a9003a1002237c0131a4111b60098cf488cf005c6f941f9802e376a0c6c18b03f20632232c29306e5118602a8ce683d707ac239425d84ba06821b8ccdd06e105260148148861f0094187410f8ada043a1f5c5db07d50d461748350842b103410a440b858211b2158c2b10c1d02660118098851f17a4147415f8816057a0d1c05503450ca63098328824719bc09140ef802e03ba0dcc2b303710bee33a82fa88af19d433d44538c9a1d2c324415b8776056c0b4444f80b6144c13044498bba10ba223c0131a150b6e28982bb85b6289c15d4433805e0694106844913a63b7a217c299144e0a5a216c2d30545107e0948ba48837016c202c12909e10da61b483e288070fdc77f43e180a234a21efc3e107be3b9a1c6c42700b20004003853d05ba204c1b4838c87db190c38c416987ee05a45ea428b839e0a2a1f5c07d0e521ffc315428185021342072c1cf165500fe20e8bed03ce039401f86390c5d00de2ee803685f717c417d41f383e606821f4c3f5151d08ae408843484531ae4173822905660b1411f80050e7a3fca040c22b0101021e2f58659010d0f661d6804c845f1ae411782e687af016c02b88988783006c04f43b99196097a1dbc1a9002a1b7a061c02b01850ed646587fa814b001c052407380e6090a1d9c89b175218a429743ab80a2001a061c445018623ea052c833100a02921d4cd4d0036339a1d2c0170a190e8e5d983bc873f03c46a74399875e1d721c7c5eb11050e1e00d83f314a1046e2498479023502962ee840d1f82293c280842301490e0e2f7803e870311f44e08b6686f300741bbc3af0eba13c21aec01d03521c741d7875486b7014c02b8cf086b30d8c7db4357803a006469343558c42193a1a6c493047b08f423f4099813217143c48023069902662e287891da60ffc04c8432829f053c327434d881e1b2a131c26303290cc61848d94863f17c46e042a38546003218ec03500720c246e986131b2a00342e585f30556369218bc5f30be2367a184c5e700190a8e2e582a28607172c15542fd85021c72175c4bf096107de0fb848085c70c5411dc6590c59)))) (q (q (q (ReplayFast.packedGroup 6 0x40419e8e6c820308ac2ee8015004e03940808613085e046a080c0150836040208dc3030019040618f800c813b144c02d8015061a0a5c12184b104961e5c7ad82b9023501ae035822b096a0ba41d68027077e0274101828503e206a400a802d0326092c3dc823301bd01ae115816500d6009c0d48015013a07d4080831b1af2080c69780af050a07c412783ad04e10a1661185891fe501ae035816504560b641af80271d3a36040d48015063609c469a83ad015e0ed4209406b82ca08ac013806b1cde184c14281a103e220442488309145a0a7a0b2c22b06be175c53b80271d3a0a5415e831b02ca09c426683ad06120f5c0a8825f077a081c3dc87731afa06a43aa40e589220b340f880e503950af61af80271d3a01ac1b38d73035200542a78d2904e2014405783ad06dd0a561af80271d3a0a542eb8a770c260af418d8271099a0eb40d18015040e14f46c442bd852a184c1af80271d3a01ac6bb831b04e206a469683ad03710a561af80271d3a068418d8015099a0c241eb81508513015413a42718bba0d7c53b83508407009c1014101882e0efc33c400b896a2d7c174879b0fa209c408086290015096e01985f105f214d478f8fa084570d7c111c0271d3a00020fac20d013a17740138c231fe6112c18584390685077602a81dc83d7005422341b980260ee20b6c3570a5d059600a84f4826b038c200411f82da11f206bc66f0815033e17d8b50811b038c6f0405f82ca017a031c165023d002e27d81b8800300040058d5306ca19d47a48d5480171f240008d5b0016018c000838b011a033c6a8408d8002035c6a6861306da023206bc00105d20af41d68d59097e2d9c4008ec91e96023627b8d3c80c700046a7806300020cf46ad86130a2200046a681a11022297404a8ce6801700046ab800b1aa2023406b8d4d09320ad41d4853a81af000400581811aa10236000800b00c70e7c6a8400b8002356c30985110016018c042846080c700040468d5a801700046a6834f1aad00063e481350002002c700806301e237e2005c001026a016406b8def002e002a06bc1350002018c6fc80d701e2380206bc0e9026a000406b8085088d035e09a800100b2002e12d8e1080031f2403180e30016377406b80e3001600046f480631bba016428881eb03f212c42b584b9084617c47c441eb8c2601646ee87d107ea0f9c40980070026025468140d781e2377a064c0851a0502762ee80d68017018c06481f50f9237fc3348fe70fa6099c15c867b1b1e03a46f5822303b2341c00d854903d6002c04e422385820c4c13c823e83d7184c28a87d304e63f9c15c80590a8e090c22787b90f2e07aa064c0c903e907ae393811c81e7144400380f31066204c00483e907cd05760ae841d027a01fc0f582d683eb1f240004095803e21ea043c6590bd6088a000c087012a0004309805903ea0e9404f41f580ba021c04a80010c260684418805907421804212842906fa027c5eb836b0a8a13646338c631ee9000670c8df5093237d4244800081af1064259886a812b0cf4043806300b202346ff4087810e07d415a808700c603c404a8dfc810f035c0318df706ce0d7c4388a77010e380a06bc0f109a102566f58d07074a159a031c135012a018c3e480d68453175439486590c5a079c1f5822881af0e2c06b8e110c2619a433d8d930456155a06bce01019f0e1c182409d912e0c12031c095026a018c04e80cf01ad08961678fe681af109c05d80d71dce37cc233838c82a70f3c280851305460b4c1f6834a81af0f3c280851305460b4c7d540cf826a0254031809d084e0f3c15f8f97044a1b6c14a8289058a092204ec09d084e0f3c2c28ee709ee035a04ec5ef0cc6109c1e781530db219ec06b80cf1ddd018e3e4809501c60e14191838b060a179c1c38e091c0e12fc334867b00c63d2c4158e9510f202721c3c5e706c62952191c5ef012a198c1c2838b026a038c18285d50db20c8c33d806301ae015c1c3848503b2102c7f343878bde033c2584385812a0e2c18286690a150bbe08180fa857f1404289842d0a0902563e48094807f177401f42a7802e0e8a0face051c1207d442b81e71c0620a432c82a683eb37b424c84851a120144001809f000e21dc41987f908fe1d3437983ad1c0607d434042a7893618b41788cb8810b1774011841d10ae079c1c480850c661574177873082a7109c02c86011c2d025604a838b054e038c09a8095070a0e0c0a982bf0bde381470484990cde19ec031801704f50e1609a80950706054c15f842700b2180470c866f093219ec6cd8489052d0afe6fa82d51bd9054e1c5866f0cf6054c153c3cf0a0d054e6c980571c02258406b8427057d02561c582a7079e0c141c382b5070a07c42bd8423022e069c0a98df3012a343a0a9c38b026a038c1e484bf175615d44008ef51d92064c0a988a31bb5045e22086590ba6045c35c84fb0d6e146c783843c879337846f78d0b0a9601441e4409580a21c7405780948af73c6424f82378afe08da1e4c6590ba6179c4d98264854f0e1c09a82a70b0e0e1c09a857b07920a846f643c9897e13fc1e48df4854f37bc7078e0112c2109c02c82a7057e0fdc06b85811a16044433d420384061be419d45879c0e161616a8e1a8af715ec702438787160e1c1e784d1842a0c121c3c38b026a0e1c70083051c0e) (ReplayFast.packedGroup 6 0x19c4090848c81d708ec65c849a817f0a1439f8ff2814f00044218d10813310cc0004097841a1c147df896700560bb41648231047e09fc0ba404380d6398201fc04300d600fa033ce750c2639aa01fc191007e010c2e68222807f010c2f9803f0302179c71b403f8be6179c2f7804300ce05b4075803f0132025c0fd82dc812f010c2f985ef0b9a025c0688d688133006468d40978be6025c2f38d64812f05b4075819100ce025c25f85cb02a607da04bc16d01d612fc021819100ce0f3c2e583df012e0eb40a9820d1f7e1c14240834b057220b41518797101a04740a380990cf20044258409987ea05c405383e2812f05b4075819100ce12fc2e5815309021c7c415406782da010c2f885f30b8a019c71980991c560df42498613012d02662f985f1008605b403381911bba026468a840d11f609a400c8007106602fa033c04303fa10342f885c5004e1f4403340a580a202920fec043004e05b42f785e70be6173413d81fd1ca20b5474e8d6883fb392c27f8e9d1ac906be22085291e3106462b4804282df0054046416d835e01ac021407b8f923962021c043061e17c42f785e70b96399472b87c91cce05bc72f84bf0a32184c72e853902b205b40c88d6e8087179c2e685cb030e07f43e48e8100f639dc021867b05ea373203dc5e7030e17c4736807b06f2061c18785e71c1507f6187801d0a961bc40004187830e0c3c2f785e71c2a1f2411981870bde179c2e682911d0e39ec16a8613078228e40fe429180f60de4119c1870be217bc2f38e72830f1f240c382330be2005c2f385cb052239d4309867b034213046dd42918be2179c735423380f6061c0ac830f000200742f885e70b960c3c0008d750cf636ec02b81a90465061e3e485e703360c3c0c380011c2e05643098e02830f172c00e867b0bce066c25f81871ba60a4473e83df0d690a460ac83471b0d081616082c70491061e0cd86130bce061c01a81590a7224e42924187897e3d2c4158e95128d023e0ac800080f703ac0d7808f0bde17cc0c3807b1c4e05646ae84eb0a722614689811f075501ee2f985e702b235942f785e70be601ec28085391c92346c25f801b0aa901ee2f785e70be63c6421184410c8a072403d8e491a3612fc00d87ea80f70fc400f840900f608120c3c1af04f61f242f785e70be6061a143c61306d909ee2f385f31c6d07ee25f8e48830f392411a8e4a82b308347df827b02b1023e0478187035f17cc2f38e3e830f023c0c381af0be6179c71141af8bde179c2f981af002e392425f81fb08be38da0d7c5f30bce391a0c3c08f01d717cc2f885e71c5d023e2f885e7011e395c04785ef0b9a179c72f830f0b96399425f87c91cce06bc3098e5d0a7205b40c3867b01d636ca0d7c5e70f92399c2f78e650b9614640b7c67b1b65023e2f3808f1cfe023c2f385f11ce217bc2f3816f0f923a120b7c30f0b963a0c7098235003a39e425f85391a6e19ec6e880eb8a2a03aa047c30f0be2179c0b78e0b1cda1f2474081a9075e023c73b80430c263b640d0817d193606ba047c5e70be239b41878e0b075e007429c830f0bce382c0d487c91a66023c6bf80af009a1ddc278416f861e17c42f785e70b961264148816d050e37ec69587c91cea05bc735867b09e2030c6dd835b02a105be309816e850f179c2f782a1061e38543e4828685230c3c14884cf1bf50a462e587c9052239d415586130a7239aa148c7c905420a1e74387cf06f239ea13dc8fb088a3fb410687050e1e0d5213ac6c107e1025e01382910576015468a407d9c6201f47194077812e01da138c05104e909be68c8d6300a20c02135cd1300a23572134cd1500a2357a0e2c1c51a7e014467a41c580a60712001ccf90006350a0f1c1d90e0a3efc0f1850284c7076406b8856849f126437e423384c6121c14341af83520ebc2a181ae811f00ac047422b83fe0b8a10ac68b04750536309814c837f19740df415582aa02b2101c01b06010476289811c8147015405141498bbe0522051c05b19f9023e0478fed11f605642a980a30885061e7a48d26811f11140474067881a061c10a85b107120f2c0338a6683fb3a746c240b7806602da047c3ef080e023a0eec4270ded074601287988317009413482b10315068e0fe823f02ae02b20c7c3d7034600d2056c0ad0656138a0bbc49904f505d608186a682df14440ee416580aa12920afc3f7008105162b9857719d5046e01282e082271264254406b8f9201aa080c15f02e903e619f8759028a0ab4070406b804e0d7c74e806b0fc2075c2eb82fb02ed01ae2b4806a813b009c170406b830203e404e806b04560ba43e8846b096a009c080838b079613f410280df04d609bc00281c902361f8a07cc09d00d603e473b410186be009c74e8367067a35cc00a84f10a9e0f8207cc16501f202740358e6b04560e0c73d84bf004e0d7c00a80e5006a064474e8d7a81f302740358e7902ca08ac0c784331af604040dd81a9002a039408980350a2a09ec02b8191050e12e433e80f90499059604e806b1cf904062f881d0813b01ac080809d05d21f4423584b50716009c1e585ad09fa148c3ac811b8586037c1358249000a05ba04ec22b05b202740358e80813b08ac04e8613002a03942b8811a813b01ac1158101004e021469d801501ca01546e98513013a0bac743410180d6)) (q (ReplayFast.packedGroup 6 0x7c071802903b21c1400086d5005a05041258249001207040818245033a037c08884b70376077c15b40318f92010c018861317da07c40f38c27012a034c00f805d0006076438280a70daa06a4278802d0282092c12480ef0382019c2e980ea808700c400b861303ce309c04a801f01c6000c03684df1b5607f40ec87050daa35ac0a081f70492088c004813e8063184c071802900621f2471440318c26034c01484df015637d423d805b03f613c4004825902a206740214029800600a420c8417010202cc035803100de038c71a406f80da000c0188035004e01ac0408071005210742ee835f01c6345c715801300a6081c6178e3a8063038c013835f1d3a00a420c8417010202cc035806d06be177401f85d1185e01bc018802700e210741fa81c5048620340498d9f1a2a357c289829701420f8c24981cf08461d6442d80b90cb21502049c20702a636a2037c031004e01ac0148419082e020405986eb00e210741fa85dd06be01b405180bd01c638b46478e9d185e097c1218d631c861dec40680af084e0b7429e809300de0f8c25d83b1021d02f603580290832105c04080b3083a038c68c4031804e01ac0148419082e0204059841d0bba01b400980bd03d600c468c40bd8bba00a420e807100d6005400980cd00da000c04080e50a2602f2066cd15019a341a072c2a308da0336095828c817b009c0358081005210741fa85dd06be038c74e8c2f19d2347c25f810c8063062c01840b386fe131408e408180d60202055c00300da0642040c0e301560202058c00300da00d43098daa815707842ee800b148a03ac0a44081800600a420e80e3014a0d7c1fa806d0322009c74e8147015e014c009825f01421dec0e7806f010204c475980e1044603b41a640a59a2e184c69040818102000c07185dd00f2142c10a80ea8103000c07185dd05e60bdc11d80799c96184c71b40718052105c20c85dd04b614d41bd84c7049900a62ee886b010201ac24980030052038c03c8ddf0702009c00a800306be01b411180ed1d3a01c411e40798c2602040358493000601b40c880e31bd200541c08297044500a61af85dd005201e40f08f0900763b5424d81be81030d7c1c9803f0bba3c92038c00300da02040c740318bbe04ac038803080f3177c018845d03da1dc2038c1211d85012e05783af04ca001c12b81b9077a1dd43fc83f907f610ac025837309ca0a7406640038006002613c81fa8007030c03880090692030408d8161000203c4036807909e210140a283990006149c1ed8cec80f301c403680790d9a04bc262825480f3030c060811b02c201b407181c504be1ea40048349000203c403c81cf02f6069c05580a51c4502ae08b8269046e3c6203cc0c30182046c0b0806d0f92038c0e280090392072c03c85d3093608ec115841105e2040c07c8697016501e60618009069238fc0ba8e2280e3030c0368071039a0bbc0f4407180e2030c1b181c300f210dc05e83f1015603d407e84f31f5e0f1407380b0817b11043e4806d0c4204ec28d8f99020a00fc07a88c10c9501e60e183ef1e3218840a74071818601b40e481cb03fe03ec0818105062a01c4208814b00f204cc07e4071839208741f7403180620804095823f04fa01c205cc6b30c5902c601f80f101fa03d427984d70436188405840a5838a0a9c71740718be60462036c231076603947d381cf04660054052817b0f5e1dfc3d5877503ce08c41e780e301e201c41208d210c2a38cc02880af065a01b440a83ff009a11642a683fc80e308c47d381cf01c608cc29881e7002a02940bd87af01e21dfc05e83ff01720fd4206826d1aba344c028807081733e9c0e78233002a02940bd87af0462038c29881e70f5603c405e83ff120206bc0b682c3017207341648249020e3a541f783f1084604941cb883509720eb407b822f073a388a05ecd5f04e2345205cc0e30a6208c47d381cf0466079c00a80a502f61ebc07880b9030209b205cc20b1f4e070c1618231035e073c1198015014a05ec3d5877503ce14c40ed80bd061e038c05c81bb07b208ba05cc9910dfe1bd437d89991336267431283c3017109b60d683991abe02bc68a41ad9aba02bc689416d8a3605b2052cfa703ce14c4119801504620c3c07181cf0352069c07881af04d235947178d1b035a16dc71f826d014a1422136c051054d06b61fa840d065a14243be83af0fe606b2134c5d30cb21ae426e811709f6132a120cfa7039e08cc00a817b0f563a443d7823101e214c40718d771ad60ffc0ca8d7104e6293c2068fc1069210dc290800900f217f454085b309f108c611880e581ca08ca033c3af00cd08ce187823284630c3c11882338a620002118c01501c63e9c0e782c303ce0b4424882cd000a083413c81470482092c13b805900a2345a0aac20d02a904862ef8120844739143098e34840b38a43918e3283fb38cc3098e2a828f35843098d6a812302440a38e968217108c085864683f708140f441f7884e01642898311052e14f4409836883d3072c0e681e50009064618e800d807e00320bac363000e29440ba85251c923fc4723417581e238ba0b8cd21003638a20b6c07907dd03062ce81d90181058600883490749030620a80c1101504de18c80be822b045409b81e5095904560e481150395054e2af8d68824305840f4826c823b) (ReplayFast.packedGroup 6 0xc03f802d084e113c2b68da705a2393a03fc2b501023904041807f1b4d020e0018d1d0102390417d8e310ac638941ed843481030ad468e81811c4a006c0788e311c8e11dc1d78159005201440dc822d034e0fd408b83ee80ff158c71282fb041238c201bc00305f900b60168e350cea00b471a8037005a024c71a4037806e387a016c02d0106387a016c07f1c7200b40408e2a80ff38dc0168e2b06c217541b38229128a10cc32c802900fe0b7c68b8033010e083c21d81cf0a660c92040c09d1bbe0094040409d8006020c70f8499003a02dc71b40818106387c04a8d17003628dc040409385f600b4715407b80060a4a016c003075e0e2c0168e350126011c24c807b1c7100b600183af005a011c0d0849310060e5425c8cbe8127024c6ef402d9bbe261471c802d1c6a024e00183af130a38e400b84da810b000c110402d805a000c33b83af002e377c01281ef08ca05ac25c849307ea122c0d98ed68107020c0448e34810738dc1c18e3b08ee060c0018e351c56009c1a98e36810300a4028800880ff025403dc0031c5603a470f83af0d8e1f5c71d407980a60022038c00303dd01be001889e80db000c1b64069800615e2025c00304b9010e001816a8063000c0be402980ca35740218d610052358c02580310f921f3c6b5404b80ca35740218d61044a012c6b540438a56010c6ae4067800606d2032c00300ce01940148d63004e0d7c2ee81811ac2147469f8c2f02ba35ac47882ba80cf060c6b240659ad2357c6b280270006175c01481d31ac5012e1b380291ac61f5c6b482351abe0d840c380ca8087000c0d080451abe010c2fa80170052358c44283590061012600181a0808b000c26440439ad203c400180291ac6066c6af40418006143a01ec003055d00ee1878000806b000c0ea4031861e000c0718d67055e0002014c00300520bec6af8031000202742648d5c806319d4018802906ca00d46b285d30ba214b415a81c4806b00a42a8852d0a720712018c17305f6357c018813500060122018c50b1ac900a601a80291aba00c43e48084806b000c67480131ac223c404f40298006358417d8d5f034200a467488f1040500a600180350b8e0bec6af87c90062068440180291a7e0ebc00b894702d6119425c801f027a0fd4249848b19b201fc23a8238806b000c17d84e11abd00c600182fb1abe00c41f284b9060d00c6333867706ca219c5bc8d6480530ce4001867502120bec6af87c9042600a2016c0030ce21382014c4e11ab90026001809e800b38742198d5c8007002401d8005006213c4001806d031e00a418783a50251002601d80050f920c3c01880e30e0a3efc10681cf03ca076c05683b70346055c13981030fa6067c06b8259017e06ec46982b6800b01b40018005006a0c3c0188d0900a631b40148ded18e200041d28433041a37dc056815700121bac424881f00850026000870503b608347df843301ae02fc1824005861e00c40148613000a000421987051f7e07940ed81a30f92002406b8259038237d46ff8e1b033a38641508e10800b00ec18780ab00b60a2c01d830f0f9202ac309803100520e9400187050096001401e8041089a160c2be81bd005901062d7865b08c618bc31885db1f8e1cc201ec029009600ec18787c90156184c01883a505f600b6278805b02a23a02002c04b0f9200a400283c7006617c426a8f8f098e134c1e6847108a5001601d830f01c6012c0dd870503521f2430980310052000c00285c500821d7c01686190c9a07c40c987b90f62399c03384a6805b17143af81a90f92184c0148003005a0f4c581806700f6109c6b8402d83521f24585815f1ccd001601d830f01c6012c0dd81a9006201b403786330c5e020c0bc865b007a00142b2802d16162b744cb8a4916322c14034845b05ca15343a384e710bd00b60d487c90c260f4c4ca8adb148e019469d400580de18bc32d803102f200ec18780e3009606ec0d487c9000601b4002833b0a6e041402283d307ba2c42002c06f006201b4319808300761cbc2ad81c903e2001401681031ebd01be01d80310052000c03784210ac215640e481f1005a092c06e810303f501be2d3865b0c5a01bc0e3864d0c9e17bc0cc406f806200ec18780ab00b606a401483a503e2107a025c30f0062038c01480030ba6196424d8185031211ac61186b905ce07fc15981b6807700c40718029000601b43e480a50076012c3098de900e2073c03785db00f2196424d81850312169c2358327093d01c601486131c520fdc001807900e2051c219820d145a0812038c0af02b501be07180310f92000c01480790ba6126c11d818501d611ac1a086b8809701b407180310f92000c01d804b1bbd00ee2ef818b004a261401d81e1148a03ac06c818c8097038c01480031c3e1f24018804b08661c147df8e2b03ca076c0d1800901ae070412c819d1c7638e416582228097038c3e48003028e00a470f80b100620294029847300de012c715406f9c7a0d8417d85f10196088c0bb8e388097038c014803108e6000c1d78257077a0f4c68b8c871916012c6b04043875e095c02583bd091e0fe42b784308063137c018800301c602540218e2b0052387c1d780d31bbe079c613801f03b21c1436a81410492098c00481c104b238ec0ce8e3908aa088a021c0d317da07c40f38143184e))) (q (q (ReplayFast.packedGroup 6 0x38b41f9809e8083006470e832f1a2a006c00e802d07ee00ec33b80391c5a019c7508375092602a403e4019807238b401d87d107ea12d433b801d005a0284005807d1a2a37742888055003203e201dc0391c5a0074016803500ae345402a8113007601041fa806500d20b440018511069a3eca034c0391c5a367c00e802d006a015c68a81130076177402a802701dd019602b80131a29010602b8d150026007401680391c5a01040498d9e8083007401680391c5a00d402b8d15022600ec0328027092601540348ba905a60d2c020812701b60384190807480d3007401680391c5a015c68a8055021a000a032c01d005a015c68a8055007238b403280830005019601c8e2d003a00b40518d9f00ae345402a8ba905a60104096850108fe3c8c03f4041839e04c40394039803a00b417d80390082034c68a40418026010202bc01d01a600b2022c5e70c460a3c09b8ff280730ce402280391c45011600e802d04a6019201cc01d005a01140148fbf0e0a0ae40e783af002e0204042803701ce010c06e888f1db20f44338866707ee01440bf8003006a19fc01c405183ce07846814045803a01a40164041819e007600e80e3042201040788e2c80830074071811b0422023405881590182346400c826e804b030c000401d81c6046c04a8051003a015c1668049008a00940438041093200d433482a51b49021e10c8028808b1f240018051010e224402b82cd0572046c04a80410926126401a80450a2a00e438d866904ce1bba022c0451b3d015e02882470cd200d424c811b00820252028c11b012a014402b8fa7059a12440628085039e07c411380d51db205fc298824b00520cbc0d58283035a09ac048823e80af022c02b8d9c812b11dc0474051879e040a01dc08b1c39008e1978d188007008c7148003005a0144001802d012a00ec71940519a4201540524003816a3484001802900a20452001c0b51a421e2c0018e28816b02d404a8e32816b008c0228e28814b0d9c0b880a48113016c2864079861e0cc203bc173003d00ee00b83af007603ec690403b802e0ebc01d8bed03ce083401480cd07ea126c725403b884e0222011ce4b007601dc03c8e451b5600b42eb802308de009c06540238046008424180ca80f30bec7198077005a175c05b81f5005101de01d80771c8a02140808dab1a4211bc27640778076175c23b80771da6103c2fc827480ef00ec6d58d2108de01e201dc32f007600b423780b91a4100ee01d81631c6500ee1978d2106be012419980d08007006c001802d014a01440618028805f00740494025803a10fc05a891b0a020fd40218087075a3b2403b401f807628dc012808b007603a40168a37003e340c0178de30bd603d2074c03b071e378a045c0f1000b17c404a82fb011611cc002408b805a3884289808b05a23672002c02d05f63884019838b01d2001208ac46f001104461878df8821f1d4403340e580b60392076c32f1a2502fe01480bf1c4e109c0628059079e15ac05e82bf1c510316197811e80af387402b87c9022a38a405981231c4d015e0148057018a376a050c109005a0cbc6cf851301da028470e4109821223ac6ee4109865e043c6cf40ed895638b4084818101da00b2087c539005a036470e80ed80461774076410d800e204c0a640d381a63774062805b02130cbc6cf4107814a071407e824f005902860508034820b02946ed40d181a200a2079c0f30051019603285dd01e503e600380f8819f00b405cc055001102be710802d065e0b4428f846903ae3464722808d017238b45298e3f01ea033c05781690776069c1d689b6817338840168049102202e468c832f1b46155c04440b9809220441fb83a70172368c2988028820701ac0c0802c81fb016c47b40ad875e02b207dc3f7008503e6409807e8007000c1e040f78006077207ac00302c903ce00181f281df000c16d40ed80061472075c0030ae103a600184c281cf000c27040e580060e4206fc00309dd03760018464818f000c06340d9800617fa066c00306e1032e001842e818b000c06240bf80060a0205ec00304c1011e00180468173000c0b340b7800613a2059c0030a3102c60018434815b000c36340ab80061a72053c00305510296001839a8147000c49d40a180060d3a04fc0030c1102760018bcc8127000c14c40878006087a040c003036101fe00183e68073000c3804035800600e46d382d11c9e020471882fb1c8211a40eb80871bca01fc01680930052016401a801501e500d603f802d010238c417d8e410072369c1688e4f0a220b34712803510ae3472049c003010238c417d8e410072369c1688e4f00fe00b4288836108d23a9401780110126128c68e40938102069471840818072369c1688e4f00fe00b40408e41046a0d1472640818072115c6d340398072389403f802d0102390414387c91c9d020600180391c4a01fc01680811a3a021c6f2867504a102060408e31010e379401c8e25003a01fc01687c91c9e145c001807f005a0cd4044c8430051020601c8e2500fe00b402d82fb1c82144c04080951a39020600187568073022468e8039012a38c201cc0871bca005401c8e4101123474011835f01023a74014403980fe00e40848675066d022604480031c82021c6f2801900fe00b40138448810f07442ec8e4681071444563814c8103) (ReplayFast.packedGroup 5 0xfd421184510eaa0f54125804f009a2f541f780ff00c2017c2cf8c00801f0024187800102b200640368079012e003a00cc009001e1264187800102b21f5c702400f8036003c00c401b815a125c24a83af002e000c1bb81a900e201240428043006e12f43bb8ed91dea11443aa80a7015601345ea8ccd00bd00660568005061e3852007c30f001e0002008c00300d6002400c80110036007c0028049061e37dc00b832f0982363a00fc36300361bc400ec30f000a000200dc01100360c3c0028d068037133418780051b1e014c0254019800a0442008c30f000a37aa007cfbf041a308c7f9844b14d90036004830f0019002e19783a4801300141878001041a2fb4001830f05f6002c0048d07018e01ac6f5400b80120c3c1e786750cf6064402d8001041a1c143e4800700160e9400785c50c36042c326400f861e001c1b2867516f237c433a80e680170c3c421800080130c3c004800500490026002830f00023efc10680451c05001e0358002800b00f4001c0e3061e0024008800f000a0074016800b0052000400a82dd0052109c02c8001002a001c2b580bd0ff2000c23c80bb05fe02fa005c5310013002400a8013001607e4000809b1a05002e00788eb001611ca004c00f003a00b4004805b01fa23ac0c84011801e00e40088019003623ac68c401b8036002c7104019802200e40b7400f801e00e4187808d002a003c008c039061e023400e802d0092021417a8da30512008a007c011001e00d400c801d005a00046c58705003e376c1af819701d5007e00e802d0a26100c0284019802200d400c85df0042009c6ce8cf50036007a013c01d005a144c00281e10e0a03dc014401f820e367200cc0050bca007401681e10e0a03ca008c019001e00442b4805d02aa000200cc01d005a004402a800f061e03140824011801e00d400880ed0ad20b440644011803a00b40288ba90f9e000a007c01502e60074016800f01d60642007c2d1006a05cc002801d005a000c288800f01ee03ac01481910022037c015813901d90046211820d0f21003e24c8b7d05fd001600c80330032004400e802f001e0c5c00f800501b200b200fc01d005a00bc00783170076006401380e48023006409c801e801f003c1688002801f00740168019007610cc0148039007e0d8400780110a7d00ee01d81390066006201dc01d005a006401c8361000a00cc01d8da300b601043e480030652203414d40418072007401683f7093900ee00e8039015d00be00c856900ed006601d80391c5a007401680191c3a00bc1fb81091a2900be00e802d0082367c01c8e2d0032387401d80571a2a23ac0178ddc80af)) (q (ReplayFast.packedGroup 3 0x3c1878019000a37ba00cc011001e0c3c00c80051bda37cc7df8089059a003200cc123000a003c18781e31a09005e187806b0749003e0078011061e001404c400f861e003c00b8001041a00dc2118009061e006200bc03700620ebc001800f003601ec3a7854508a206a400b8e950eea3a441ca835d009e01342ca8195097213642b780ff042e09cc00f806300c201ba00fc009033e30b200dc3af008e0024007830f000208342578009061e0004106800f011e38041d7805507ee027421180199846382a007c3af002e0374001800f0352125c24a8493075e005c0388049010a010c01b810f097a1ddc0948ed91dea) (ReplayFast.packedGroup 2 0x1830f000a10cc01e8000800b007400380110016030c009805d000a00243e4800f061e37bc6fa84a11bda1c147df851103b6035c1758df2801700240ac80090022000c3e4800f061e006400a801708f6002c6f7800d04c602cc23340198012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27395 : (runProg 6 (evenMask 217) (s27395,get4 s27395 0) p27395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h52 h57 h68 h69 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s27395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u119 Z1181 119),Z4970,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1948 u54 54),Z6071,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2672,Z7539,Z2672,Z2672⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1397 89),Z5177,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6410,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7822 u52 52),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4212,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1574 32),Z5368,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6944,Z2295,Z2295⟩,(R Z3130 u57 57)⟩,⟨⟨Z920,Z4757,Z920,Z920⟩,⟨Z1759,Z5720,Z1759,Z1759⟩,⟨(R u112 Z2431 112),Z7157,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1218 32),Z5035,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R u118 Z2776 118),Z7590,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨(R u32 Z1432 32),Z5242,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u10 10),Z6533,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z2997⟩,⟨⟨Z648,Z4401,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5402,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,Z6970,Z2330,Z2330⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z985 u81 81),Z4816,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1808,Z5767,Z1808,Z1808⟩,⟨(R u48 Z2471 48),Z7415,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5071,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u119 Z2017 119),Z6310,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2830 119),Z7615,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z404 u68 68),Z3993,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5280,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R Z2211 u11 11),Z6592,(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3035⟩,⟨⟨(R u74 Z714 74),Z4588,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1649 96),Z5511,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),Z7072,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3264⟩,⟨⟨(R Z1041 u68 68),Z4902,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1858,Z5842,Z1858,Z1858⟩,⟨(R u49 Z2501 49),Z7460,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3531⟩⟩,⟨⟨⟨Z251,Z3803,Z251,Z251⟩,⟨(R u89 Z1340 89),Z5137,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2050 48),Z6351,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2879 118),Z7753,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4032,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5321,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6704,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3099⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4720,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5637,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),Z7099,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3326⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4944,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1891,Z5879,Z1891,Z1891⟩,⟨(R u113 Z2556 113),Z7494,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1188 85),Z4981,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1954,(R Z6080 u52 52),Z1954,Z1954⟩,⟨Z2676,Z7545,Z2676,Z2676⟩⟩,⟨⟨Z308,Z3864,Z308,Z308⟩,⟨(R u75 Z1405 75),Z5186,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2121,Z6418,Z2121,Z2121⟩,Z2978⟩,⟨⟨Z618,Z4229,Z618,Z618⟩,⟨(R u32 Z1578 32),Z5381,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2307,Z6951,Z2307,Z2307⟩,Z3138⟩,⟨⟨(R Z932 u81 81),Z4773,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1763,Z5733,Z1763,Z1763⟩,⟨(R u112 Z2435 112),Z7172,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1232 96),Z5056,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,Z6138,Z1992,Z1992⟩,⟨(R u118 Z2780 118),Z7596,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z349 u69 69),Z3886,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1446 96),Z5259,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2169 74),Z6542,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3006⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4449,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z5414,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2336,Z7001,Z2336,Z2336⟩,(R u118 Z3189 118)⟩,⟨⟨(R u4 Z992 4),Z4854,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1815,Z5782,Z1815,Z1815⟩,⟨(R u112 Z2475 112),Z7421,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3760,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5080,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u119 Z2022 119),Z6318,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7621 u52 52),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4007,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1506 85),Z5298,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2226,(R Z6606 u52 52),Z2226,Z2226⟩,Z3049⟩,⟨⟨Z738,Z4619,Z738,Z738⟩,⟨(R u96 Z1653 96),Z5543,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),Z7080,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4907,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1868 u68 68),Z5852,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2509 113),Z7466,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3538⟩⟩,⟨⟨⟨Z263,Z3828,Z263,Z263⟩,⟨(R u74 Z1347 74),Z5141,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2065 112),Z6366,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7769,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R u75 Z546 75),Z4104,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1535 32),Z5332,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6888,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3104⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4732,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5652,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z7105,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3333⟩,⟨⟨(R u118 Z1134 118),Z4951,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1897,Z5943,Z1897,Z1897⟩,⟨(R u113 Z2603 113),Z7500,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨Z1201,Z4990,Z1201,Z1201⟩,⟨(R u118 Z1958 118),Z6096,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2680,Z7551,Z2680,Z2680⟩⟩,⟨⟨(R Z321 u3 3),Z3870,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1418 32),Z5197,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2135 u73 73),Z6424,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z2985⟩,⟨⟨Z627,Z4293,Z627,Z627⟩,⟨(R u32 Z1582 32),Z5385,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,Z6958,Z2312,Z2312⟩,(R Z3152 u117 117)⟩,⟨⟨(R Z958 u51 51),Z4788,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1787 u3 3),Z5742,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2457 48),Z7403,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3704,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1241 96),Z5062,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2001 u55 55),(R Z6146 u52 52),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7602,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z356,Z3954,Z356,Z356⟩,⟨(R u96 Z1456 96),Z5264,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2178 74),(R Z6548 u52 52),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨(R u32 Z1638 32),Z5459,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2342,(R Z7010 u52 52),Z2342,Z2342⟩,Z3207⟩,⟨⟨Z1022,Z4862,Z1022,Z1022⟩,⟨(R u4 Z1825 4),Z5791,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u112 Z2479 112),Z7446,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5097,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2032 48),(R Z6326 u52 52),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7632,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z502 74),Z4015,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u89 Z1511 89),Z5306,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u75 Z2231 75),(R Z6630 u52 52),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3068⟩,⟨⟨Z748,Z4673,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5583,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z7087,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4926,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1873,Z5861,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7476 u52 52),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3564⟩⟩,⟨⟨⟨Z270,Z3832,Z270,Z270⟩,⟨(R u74 Z1353 74),Z5146,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2073 112),Z6371,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z7784 u52 52),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4148,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1549 96),Z5342,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R Z6895 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3109⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4738,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1735 u50 50),Z5697,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2407 48),Z7136,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3341⟩,⟨⟨Z1148,Z4957,Z1148,Z1148⟩,⟨(R (R Z1922 u69 69) u117 117),Z6046,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7525 u52 52),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z5012,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1967 118),Z6116,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2772 118),Z7565,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨(R u32 Z1425 32),Z5217,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z6442,Z2144,Z2144⟩,Z2992⟩,⟨⟨Z634,Z4387,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5394,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2317,Z6964,Z2317,Z2317⟩,(R Z3157 u117 117)⟩,⟨⟨Z967,Z4794,Z967,Z967⟩,⟨Z1796,Z5746,Z1796,Z1796⟩,⟨(R u48 Z2464 48),Z7409,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3716,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u89 Z1281 89),Z5066,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2007,Z6162,Z2007,Z2007⟩,⟨(R u119 Z2820 119),Z7609,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u4 Z372 4),Z3981,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,Z3030⟩,⟨⟨(R Z694 u10 10),Z4535,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1645 96),Z5472,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2346,(R Z7025 u52 52),Z2346,Z2346⟩,(R Z3236 u55 55)⟩,⟨⟨Z1037,Z4882,Z1037,Z1037⟩,⟨Z1847,Z5831,Z1847,Z1847⟩,⟨(R u112 Z2483 112),Z7454,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3771,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5116,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2041 48),Z6346,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7740,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4025,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5317,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),(R Z6664 u52 52),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3080⟩,⟨⟨(R u75 Z768 75),Z4697,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5609,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2385 112),Z7093,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3321⟩,⟨⟨(R u85 Z1124 85),Z4939,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1880,Z5868,Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z7488,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3577⟩⟩,⟨⟨⟨Z289,Z3852,Z289,Z289⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5156,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2084,(R Z6380 u52 52),Z2084,Z2084⟩,⟨Z2958,(R Z7805 u52 52),Z2958,Z2958⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4172,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1559 96),Z5346,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z6937,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3119⟩,⟨⟨(R Z905 u50 50),Z4744,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1750,Z5707,Z1750,Z1750⟩,⟨(R u48 Z2411 48),Z7145,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3359⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z4966,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z7532,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1185 85),Z4971,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1950 u54 54),Z6074,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2673,(R Z7540 u52 52),Z2673,Z2673⟩⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5183,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2110,Z6414,Z2110,Z2110⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7840 u52 52),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4215,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1575 32),Z5373,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2302,Z6946,Z2302,Z2302⟩,(R Z3131 u57 57)⟩,⟨⟨Z927,Z4758,Z927,Z927⟩,⟨Z1760,Z5727,Z1760,Z1760⟩,⟨(R u112 Z2432 112),(R Z7160 u52 52),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1219 32),Z5041,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z6132,Z1977,Z1977⟩,⟨(R u118 Z2777 118),(R Z7591 u52 52),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5247,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6534,Z2164,Z2164⟩,Z2998⟩,⟨⟨Z654,Z4403,Z654,Z654⟩,⟨(R u96 Z1607 96),Z5403,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6992,Z2332,Z2332⟩,Z3181⟩,⟨⟨(R Z986 u81 81),Z4828,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1812,Z5773,Z1812,Z1812⟩,⟨(R u112 Z2472 112),Z7416,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5072,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2018,Z6312,Z2018,Z2018⟩,⟨(R u119 Z2831 119),Z7616,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z405 u68 68),Z3995,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u85 Z1500 85),Z5287,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2217,Z6598,Z2217,Z2217⟩,Z3046⟩,⟨⟨(R u74 Z715 74),Z4601,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1650 96),Z5534,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),Z7073,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u85 Z1070 85),Z4903,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1865,Z5846,Z1865,Z1865⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7461,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3533⟩⟩,⟨⟨⟨Z258,Z3823,Z258,Z258⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5138,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2058 112),Z6361,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R Z7756 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z543 75),Z4059,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1532 32),Z5328,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6712,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3100⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4728,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5642,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2390 112),Z7100,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3327⟩,⟨⟨(R u85 Z1129 85),Z4945,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1893,Z5895,Z1893,Z1893⟩,⟨(R u113 Z2557 113),(R Z7495 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4982,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1955,Z6090,Z1955,Z1955⟩,⟨Z2677,(R Z7546 u52 52),Z2677,Z2677⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨(R u75 Z1406 75),Z5189,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2131 u73 73),Z6419,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2979⟩,⟨⟨Z620,Z4231,Z620,Z620⟩,⟨(R u32 Z1579 32),Z5382,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2309,Z6952,Z2309,Z2309⟩,Z3141⟩,⟨⟨(R Z933 u81 81),Z4774,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1765,Z5737,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z7398,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3699,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1235 96),Z5057,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1995,Z6142,Z1995,Z1995⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7597,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R Z350 u69 69),Z3894,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1450 96),Z5260,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2171 74),(R Z6545 u52 52),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3009⟩,⟨⟨(R Z668 u69 69),Z4493,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1629 32),Z5416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2338,(R Z7003 u52 52),Z2338,Z2338⟩,Z3190⟩,⟨⟨(R Z1011 u52 52),Z4859,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1817,Z5785,Z1817,Z1817⟩,⟨(R u112 Z2476 112),Z7422,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3761,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1307,Z5083,Z1307,Z1307⟩,⟨(R u119 Z2023 119),Z6320,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7622 u52 52),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u74 Z499 74),Z4009,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u85 Z1507 85),Z5303,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u75 Z2228 75),(R Z6608 u52 52),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3050⟩,⟨⟨Z739,Z4627,Z739,Z739⟩,⟨(R u96 Z1654 96),Z5544,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),Z7082,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4910,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1869 u68 68),Z5855,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2512 113),Z7467,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3539⟩⟩,⟨⟨⟨Z267,Z3829,Z267,Z267⟩,⟨(R u74 Z1349 74),Z5143,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2067 112),Z6368,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),(R Z7770 u52 52),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z547 75),Z4124,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1546 96),Z5333,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6891,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3105⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4733,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1730,Z5658,Z1730,Z1730⟩,⟨(R u48 Z2404 48),Z7106,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3335⟩,⟨⟨(R u118 Z1137 118),Z4952,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R u113 Z2604 113),Z7522,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3670,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1203 32),Z5001,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z6098,Z1959,Z1959⟩,⟨(R u49 Z2698 49),(R Z7554 u52 52),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z322 u3 3),Z3873,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1419 32),Z5198,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,(R Z6425 u52 52),Z2136,Z2136⟩,Z2988⟩,⟨⟨Z628,Z4339,Z628,Z628⟩,⟨(R u96 Z1599 96),Z5389,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,Z6961,Z2313,Z2313⟩,(R Z3153 u117 117)⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4789,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5743,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z7404,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3706,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1242 96),Z5063,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2002 u55 55),(R Z6148 u52 52),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7604,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u4 Z359 4),Z3973,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u96 Z1457 96),Z5265,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2180 74),Z6560,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z680,Z4519,Z680,Z680⟩,⟨(R u32 Z1642 32),Z5464,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,(R Z7016 u52 52),Z2343,Z2343⟩,Z3211⟩,⟨⟨Z1028,Z4863,Z1028,Z1028⟩,⟨(R Z1839 u52 52),Z5815,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2480 112),(R Z7447 u52 52),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3765,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5100,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2035 48),(R Z6328 u52 52),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7733,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u74 Z503 74),Z4017,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1512 85),Z5309,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u75 Z2233 75),(R Z6632 u52 52),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3075⟩,⟨⟨(R Z749 u11 11),Z4685,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1658 96),Z5597,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z7088,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3317⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4932,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1874,Z5862,Z1874,Z1874⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7478 u52 52),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3569⟩⟩,⟨⟨⟨Z272,Z3843,Z272,Z272⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6374,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7785 u52 52),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u75 Z558 75),Z4159,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1556 96),Z5343,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z6932,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3113⟩,⟨⟨Z883,Z4739,Z883,Z883⟩,⟨(R Z1736 u50 50),Z5701,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2408 48),Z7137,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3351⟩,⟨⟨(R Z1169 u21 21),Z4958,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6048,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7529,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),Z5013,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R u118 Z2773 118),Z7566,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z332,Z3877,Z332,Z332⟩,⟨(R u32 Z1426 32),Z5224,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,Z6444,Z2153,Z2153⟩,Z2993⟩,⟨⟨(R Z643 u9 9),Z4389,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1603 96),Z5396,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,(R Z6965 u52 52),Z2318,Z2318⟩,Z3158⟩,⟨⟨Z968,Z4797,Z968,Z968⟩,⟨Z1797,Z5751,Z1797,Z1797⟩,⟨(R u48 Z2465 48),Z7410,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u89 Z1284 89),Z5068,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u119 Z2009 119),Z6166,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z7610,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z377,Z3983,Z377,Z377⟩,⟨Z1476,Z5271,Z1476,Z1476⟩,⟨Z2197,Z6576,Z2197,Z2197⟩,Z3031⟩,⟨⟨(R Z697 u10 10),Z4536,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1646 96),Z5483,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2347,(R Z7026 u52 52),Z2347,Z2347⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z1038 u68 68),Z4888,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1850,Z5834,Z1850,Z1850⟩,⟨(R u112 Z2484 112),(R Z7455 u52 52),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3773,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u89 Z1337 89),Z5122,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2045 48),Z6348,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7741,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4027,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5318,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),(R Z6666 u52 52),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3082⟩,⟨⟨Z774,Z4700,Z774,Z774⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5610,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2386 112),Z7094,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3322⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4940,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1881,Z5870,Z1881,Z1881⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7491,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3579⟩⟩,⟨⟨⟨Z293,Z3854,Z293,Z293⟩,⟨(R u89 Z1390 89),Z5160,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2105 u9 9),Z6390,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2959,(R Z7806 u52 52),Z2959,Z2959⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4197,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1560 96),Z5354,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z6938,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3120⟩,⟨⟨(R Z906 u50 50),Z4746,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1751,Z5712,Z1751,Z1751⟩,⟨(R u112 Z2428 112),(R Z7146 u52 52),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3372⟩,⟨⟨(R u85 Z1175 85),Z4967,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1942,Z6064,Z1942,Z1942⟩,⟨Z2664,(R Z7533 u52 52),Z2664,Z2664⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1186 85),Z4972,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1951,Z6076,Z1951,Z1951⟩,⟨Z2674,Z7543,Z2674,Z2674⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5184,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2112,Z6416,Z2112,Z2112⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7841 u52 52),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4221,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1576 32),Z5374,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,Z6949,Z2303,Z2303⟩,Z3132⟩,⟨⟨(R Z930 u81 81),Z4763,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1761,Z5728,Z1761,Z1761⟩,⟨(R u112 Z2433 112),(R Z7161 u52 52),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3686,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1221 32),Z5053,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1981,Z6134,Z1981,Z1981⟩,⟨(R u118 Z2778 118),Z7594,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z347 u69 69),Z3884,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1444 96),Z5253,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2166 74),Z6535,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z2999⟩,⟨⟨Z660,Z4431,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5407,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6993,Z2333,Z2333⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z988 u81 81),Z4848,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1813,Z5778,Z1813,Z1813⟩,⟨(R u112 Z2473 112),(R Z7417 u52 52),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3758,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5077,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u119 Z2019 119),Z6314,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2832 119),Z7617,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u74 Z496 74),Z3997,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1501 85),Z5293,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u75 Z2219 75),Z6600,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3047⟩,⟨⟨Z721,Z4604,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5537,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),Z7075,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4904,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1866 u68 68),Z5849,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2506 113),(R Z7462 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3534⟩⟩,⟨⟨⟨Z261,Z3826,Z261,Z261⟩,⟨(R u89 Z1342 89),Z5139,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2061 112),Z6362,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R Z7757 u52 52),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z544 75),Z4091,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1533 32),Z5330,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6886,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3101⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4729,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5649,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,(R Z7101 u52 52),Z2401,Z2401⟩,Z3328⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4946,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1894,(R Z5930 u52 52),Z1894,Z1894⟩,⟨(R u113 Z2558 113),Z7498,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4983,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u118 Z1956 118),Z6092,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2678,Z7549,Z2678,Z2678⟩⟩,⟨⟨Z310,Z3868,Z310,Z310⟩,⟨Z1413,Z5191,Z1413,Z1413⟩,⟨(R Z2133 u73 73),Z6422,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2982⟩,⟨⟨Z621,Z4233,Z621,Z621⟩,⟨(R u32 Z1580 32),Z5383,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,(R Z6953 u52 52),Z2310,Z2310⟩,Z3144⟩,⟨⟨(R Z934 u81 81),Z4778,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1770,Z5738,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z7401,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1236 96),Z5058,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1998 u55 55),Z6143,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7598,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R Z352 u69 69),Z3902,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1451 96),Z5261,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2172 74),(R Z6546 u52 52),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3018⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4509,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1632 32),Z5417,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2339,Z7008,Z2339,Z2339⟩,(R u118 Z3201 118)⟩,⟨⟨Z1016,Z4860,Z1016,Z1016⟩,⟨Z1818,Z5787,Z1818,Z1818⟩,⟨(R u112 Z2477 112),Z7444,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3762,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1322,Z5091,Z1322,Z1322⟩,⟨Z2025,Z6322,Z2025,Z2025⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7630,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z500 74),Z4011,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5304,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2229,Z6623,Z2229,Z2229⟩,Z3051⟩,⟨⟨Z740,Z4629,Z740,Z740⟩,⟨(R u96 Z1655 96),Z5550,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),Z7085,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4916,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1870 u68 68),Z5856,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2513 113),(R Z7468 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3540⟩⟩,⟨⟨⟨Z268,Z3830,Z268,Z268⟩,⟨(R u74 Z1350 74),Z5144,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2070 112),Z6369,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),(R Z7776 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z548 75),Z4135,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1547 96),Z5334,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6892,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3107⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4734,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1733 u50 50),Z5671,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2405 48),Z7128,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3337⟩,⟨⟨(R u118 Z1139 118),Z4953,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1919 u69 69),Z6032,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2605 113),Z7523,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1206 32),Z5004,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1960 118),Z6110,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),(R Z7555 u52 52),(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨(R Z323 u3 3),Z3874,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1420 32),Z5203,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2138,(R Z6426 u52 52),Z2138,Z2138⟩,Z2989⟩,⟨⟨Z632,Z4349,Z632,Z632⟩,⟨(R u96 Z1600 96),Z5390,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,Z6962,Z2314,Z2314⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4790,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5744,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),(R Z7405 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,Z6158,Z2004,Z2004⟩,⟨(R u119 Z2818 119),Z7605,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u4 Z360 4),Z3977,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1458 96),Z5266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2182 74),Z6561,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3026⟩,⟨⟨(R Z692 u10 10),Z4529,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1643 96),Z5465,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,Z7021,Z2344,Z2344⟩,Z3234⟩,⟨⟨Z1030,Z4867,Z1030,Z1030⟩,⟨Z1845,Z5816,Z1845,Z1845⟩,⟨(R u112 Z2481 112),Z7452,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3767,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1333 u10 10),Z5104,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z6338,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7734,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u74 Z504 74),Z4019,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1519,Z5311,Z1519,Z1519⟩,⟨(R u75 Z2235 75),Z6650,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u75 Z761 75),Z4689,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨(R u112 Z2377 112),(R Z7089 u52 52),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3318⟩,⟨⟨(R Z1121 u54 54),Z4937,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1875,Z5865,Z1875,Z1875⟩,⟨(R u113 Z2550 113),Z7486,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩⟩,⟨⟨⟨Z287,Z3847,Z287,Z287⟩,⟨(R (R Z1381 u11 11) u25 25),Z5148,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2076 112),(R Z6377 u52 52),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7786 u52 52),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4169,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1557 96),Z5344,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6933,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3114⟩,⟨⟨Z894,Z4740,Z894,Z894⟩,⟨(R Z1737 u50 50),Z5704,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2409 48),(R Z7139 u52 52),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3352⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4959,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z7530,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1215 32),Z5014,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1969 118),Z6119,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2774 118),Z7588,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z333,Z3878,Z333,Z333⟩,⟨(R u32 Z1430 32),Z5225,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2158 u10 10),Z6446,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z2994⟩,⟨⟨(R Z644 u9 9),Z4391,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1604 96),Z5397,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,Z6968,Z2326,Z2326⟩,Z3164⟩,⟨⟨(R Z983 u81 81),Z4798,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1798,Z5752,Z1798,Z1798⟩,⟨(R u48 Z2466 48),Z7413,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3724,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u89 Z1287 89),Z5069,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u119 Z2015 119),Z6294,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2822 119),Z7611,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z400 u68 68),Z3985,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1482,Z5272,Z1482,Z1482⟩,⟨Z2200,(R Z6578 u52 52),Z2200,Z2200⟩,Z3032⟩,⟨⟨(R u74 Z702 74),Z4559,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1647 96),Z5505,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z7068,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z1039 u68 68),Z4893,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1852,Z5836,Z1852,Z1852⟩,⟨(R u112 Z2485 112),Z7458,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3510⟩⟩,⟨⟨⟨Z247,Z3774,Z247,Z247⟩,⟨(R u89 Z1338 89),Z5127,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2047 48),Z6349,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z7742 u52 52),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4029,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5319,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R Z6668 u52 52),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3086⟩,⟨⟨Z777,Z4701,Z777,Z777⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5616,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2387 112),Z7097,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3323⟩,⟨⟨(R u85 Z1126 85),Z4942,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1885,Z5871,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7492,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3591⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3855,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u75 Z1394 75),Z5167,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6394,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2962,(R Z7807 u52 52),Z2962,Z2962⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4199,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1561 96),Z5356,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6939,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3121⟩,⟨⟨(R Z907 u50 50),Z4751,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1755,Z5715,Z1755,Z1755⟩,⟨(R u112 Z2429 112),Z7150,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3375⟩,⟨⟨(R u85 Z1177 85),Z4968,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1945 u54 54),Z6066,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2670,Z7536,Z2670,Z2670⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3654,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4978,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u118 Z1953 118),(R Z6078 u52 52),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2675,Z7544,Z2675,Z2675⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5185,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2115,Z6417,Z2115,Z2115⟩,⟨Z2973,(R Z7842 u52 52),Z2973,Z2973⟩⟩,⟨⟨(R u75 Z601 75),Z4223,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1577 32),Z5375,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,Z6950,Z2305,Z2305⟩,Z3135⟩,⟨⟨(R Z931 u81 81),Z4768,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1762,Z5729,Z1762,Z1762⟩,⟨(R u112 Z2434 112),(R Z7162 u52 52),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3688,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1229 96),Z5055,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1990,Z6136,Z1990,Z1990⟩,⟨(R u118 Z2779 118),Z7595,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z348 u69 69),Z3885,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1445 96),Z5258,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,Z6536,Z2167,Z2167⟩,Z3005⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4445,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1627 32),Z5409,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2334,(R Z6995 u52 52),Z2334,Z2334⟩,(R Z3184 u54 54)⟩,⟨⟨Z989,Z4851,Z989,Z989⟩,⟨Z1814,Z5781,Z1814,Z1814⟩,⟨(R u112 Z2474 112),Z7420,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3759,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5079,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u119 Z2020 119),Z6316,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2833 119),(R Z7620 u52 52),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4005,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5297,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u75 Z2224 75),Z6604,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3048⟩,⟨⟨Z724,Z4617,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5542,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),(R Z7076 u52 52),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4905,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1867 u68 68),Z5851,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2508 113),Z7465,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩⟩,⟨⟨⟨Z262,Z3827,Z262,Z262⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5140,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2064 112),Z6363,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R Z7758 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z545 75),Z4101,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1534 32),Z5331,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6887,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3103⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4731,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5651,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z7104,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3331⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z4947,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1896,Z5942,Z1896,Z1896⟩,⟨(R u119 (R u113 Z2602 113) 119),Z7499,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3666,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u119 Z1193 119),Z4984,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨Z2679,Z7550,Z2679,Z2679⟩⟩,⟨⟨Z320,Z3869,Z320,Z320⟩,⟨(R u32 Z1414 32),Z5192,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2134 u73 73),Z6423,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z2984⟩,⟨⟨Z622,Z4236,Z622,Z622⟩,⟨(R u32 Z1581 32),Z5384,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,Z6957,Z2311,Z2311⟩,Z3147⟩,⟨⟨Z936,Z4779,Z936,Z936⟩,⟨(R Z1786 u51 51),Z5741,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2456 48),Z7402,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1238 96),Z5059,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1999,Z6144,Z1999,Z1999⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7599 u52 52),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u4 Z354 4),Z3938,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u96 Z1452 96),Z5263,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2177 74),(R Z6547 u52 52),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4511,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z5433,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2341,Z7009,Z2341,Z2341⟩,(R u118 Z3204 118)⟩,⟨⟨Z1017,Z4861,Z1017,Z1017⟩,⟨(R u4 Z1822 4),Z5788,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u112 Z2478 112),Z7445,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3763,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1325,Z5092,Z1325,Z1325⟩,⟨Z2030,Z6324,Z2030,Z2030⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7631,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u74 Z501 74),Z4013,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5305,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u75 Z2230 75),Z6628,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3052⟩,⟨⟨(R Z747 u11 11),Z4639,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1656 96),Z5565,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z7086,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1095,Z4921,Z1095,Z1095⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u113 Z2518 113),Z7473,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3542⟩⟩,⟨⟨⟨Z269,Z3831,Z269,Z269⟩,⟨(R u74 Z1352 74),Z5145,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2071 112),Z6370,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7781,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u75 Z556 75),Z4147,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1548 96),Z5339,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6893,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3108⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4735,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,Z5692,Z1734,Z1734⟩,⟨(R u48 Z2406 48),(R Z7131 u52 52),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3339⟩,⟨⟨(R u118 Z1140 118),Z4956,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6042,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7524,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1209 32),Z5007,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1962 118),Z6114,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2771 118),(R Z7556 u52 52),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3875,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1424 32),Z5211,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,(R Z6428 u52 52),Z2141,Z2141⟩,Z2991⟩,⟨⟨Z633,Z4383,Z633,Z633⟩,⟨(R u96 Z1601 96),Z5391,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,Z6963,Z2315,Z2315⟩,(R Z3156 u117 117)⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4791,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5745,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),Z7408,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2006 119),Z6160,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2819 119),(R Z7606 u52 52),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u4 Z365 4),Z3979,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1463,Z5267,Z1463,Z1463⟩,⟨Z2183,Z6566,Z2183,Z2183⟩,Z3029⟩,⟨⟨(R Z693 u10 10),Z4533,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1644 96),Z5466,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,(R Z7024 u52 52),Z2345,Z2345⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z1036 u68 68),Z4878,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1846,Z5830,Z1846,Z1846⟩,⟨(R u112 Z2482 112),Z7453,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3769,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 Z1335 89),Z5110,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2039 48),Z6342,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7735 u52 52),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u74 Z505 74),Z4023,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1520 32),Z5312,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z6652,Z2236,Z2236⟩,(R Z3078 u52 52)⟩,⟨⟨(R u75 Z767 75),Z4693,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5608,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2378 112),Z7092,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3319⟩,⟨⟨(R u85 Z1122 85),Z4938,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1879,Z5867,Z1879,Z1879⟩,⟨(R u113 Z2551 113),Z7487,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩⟩,⟨⟨⟨Z288,Z3848,Z288,Z288⟩,⟨(R u89 Z1388 89),Z5152,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2083,(R Z6378 u52 52),Z2083,Z2083⟩,⟨Z2946,(R Z7797 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4171,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5345,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6936,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3115⟩,⟨⟨Z904,Z4741,Z904,Z904⟩,⟨Z1749,Z5706,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z7144,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3357⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z4965,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨Z1931,Z6052,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z7531,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3682,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1216 32),Z5020,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1970 118),Z6120,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2775 118),Z7589,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z344,Z3879,Z344,Z344⟩,⟨(R u32 Z1431 32),Z5230,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2159 u10 10),Z6448,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2995⟩,⟨⟨Z647,Z4399,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5398,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,Z6969,Z2327,Z2327⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z984 u81 81),Z4803,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1799,Z5760,Z1799,Z1799⟩,⟨(R u48 Z2468 48),Z7414,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u89 Z1293 89),Z5070,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2016,Z6298,Z2016,Z2016⟩,⟨(R u119 Z2823 119),(R Z7612 u52 52),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z403,Z3987,Z403,Z403⟩,⟨(R (R Z1487 u21 21) u25 25),Z5276,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2203,(R Z6580 u52 52),Z2203,Z2203⟩,Z3034⟩,⟨⟨(R u74 Z703 74),Z4587,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1648 96),Z5507,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),Z7069,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3260⟩,⟨⟨(R Z1040 u68 68),Z4900,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1856,Z5837,Z1856,Z1856⟩,⟨(R u112 Z2487 112),Z7459,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3528⟩⟩,⟨⟨⟨Z250,Z3801,Z250,Z250⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5133,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2048 48),Z6350,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2872 119),(R Z7748 u52 52),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4031,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5320,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R Z6672 u52 52),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3092⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4705,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z7098,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3325⟩,⟨⟨(R u85 Z1127 85),Z4943,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1887,Z5872,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7493,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3613⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3857,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u75 Z1396 75),Z5173,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6398,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2965,(R Z7820 u52 52),Z2965,Z2965⟩⟩,⟨⟨Z565,Z4211,Z565,Z565⟩,⟨(R u32 Z1573 32),Z5362,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R Z6940 u52 52),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3125⟩,⟨⟨(R Z908 u50 50),Z4752,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1757,Z5716,Z1757,Z1757⟩,⟨(R u112 Z2430 112),(R Z7152 u52 52),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3378⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z4969,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1946,Z6068,Z1946,Z1946⟩,⟨Z2671,Z7538,Z2671,Z2671⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27395 ok27395)
