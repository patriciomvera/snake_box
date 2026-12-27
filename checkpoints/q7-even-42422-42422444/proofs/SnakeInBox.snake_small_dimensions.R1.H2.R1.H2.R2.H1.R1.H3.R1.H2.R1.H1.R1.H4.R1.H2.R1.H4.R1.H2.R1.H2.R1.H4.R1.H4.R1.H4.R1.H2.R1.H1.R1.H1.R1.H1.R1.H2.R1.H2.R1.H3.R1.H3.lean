import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s21606 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 9371927861033094037534) (lf 2113570) (lf 2113570)) (node (lf 7010591510958326464662) (lf 141298250317844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241755165) (lf 3375405)) (node (node (lf 1253401) (lf 9371927869829187059758) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 1157533967831318578) (lf 8523341871) (lf 8523341871)) (lf 15503777959) (lf 3260777)) (node (node (lf 1324087979945549858) (lf 8043708267617806041160) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107132035271) (lf 882803388063301644) (lf 128107132035271) (lf 128107132035271)) (lf 68727329169461) (lf 954848888546943004)) (node (node (lf 11879702701) (lf 88519812956168) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 1107975676205760538) (lf 64327135158341) (lf 64327135158341)) (lf 69826975227967) (lf 1144026463994478627))) (node (node (node (lf 24740957921293) (lf 8855364989270316662824) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 1157540563022135318) (lf 12416639145) (lf 12416639145)) (lf 8523604047) (lf 3424567)) (node (node (lf 15944730714125) (lf 9372026952319524274228) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 1157552660871446598) (lf 1564849) (lf 1564849)) (lf 9150666052578913616040) (lf 3277175)) (node (node (lf 89464347826477860678582308) (lf 9371900864724097204300) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5167947789) (lf 891802890870751246) (lf 5167947789) (lf 5167947789)) (lf 66528440148023) (lf 1080950779503992862)) (node (node (lf 1378133375436873762) (lf 10804641804) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426781003847) (lf 9224119724561060380708) (lf 65426781003847) (lf 65426781003847)) (lf 2105597) (lf 1080983764853276707))) (node (node (node (lf 26939175854093) (lf 9371765739143089799212) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873339) (lf 141303753916442) (lf 16845873339) (lf 16845873339)) (lf 1827025) (lf 3293511)) (node (node (lf 86441664369572614550765582) (lf 9298140897932261146678) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857270853) (lf 1157562559160598638) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 132507191861423) (lf 3473791)) (node (node (lf 12550791341) (lf 9371909873022863589454) (lf 12550791341) (lf 12550791341)) (node (lf 1071978771065200838) (lf 1098976173398310926) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 66528440393833) (lf 918829986595848227)) (node (node (lf 93091568025198314593222676) (lf 141300532297740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 7305712385186817523750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567) (lf 7527055287578597376016))) (node (node (node (lf 1237015) (lf 7896026214343152943150) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 1125990075454144548) (lf 12685107357) (lf 12685107357)) (lf 16443580645) (lf 3424597)) (node (node (lf 417827) (lf 9298122885732774887482) (lf 417827) (lf 417827)) (node (lf 179226167279687) (lf 90162369511436) (lf 179226167279687) (lf 179226167279687)) (lf 9445818464106941382832) (lf 1116971880478433296)) (node (node (lf 11879702695) (lf 9371927891819419615318) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 6567779563046216957974) (lf 16174948557) (lf 16174948557)) (lf 140204578660539) (lf 927843783054671907)) (node (node (lf 93694038668630720082395158) (lf 91270269943822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8255152219) (lf 8560235103986494619698) (lf 8255152219) (lf 8255152219)) (lf 3244315) (lf 7600977378459460927516)))) (node (node (node (node (lf 40134926016521) (lf 8043618178033072422952) (lf 40134926016521) (lf 40134926016521)) (node (lf 1515577) (lf 141302814277652) (lf 1515577) (lf 1515577)) (lf 16980353243) (lf 3359023)) (node (node (lf 84628054252200188107194376) (lf 9372080992216517935150) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 1157555958064201778) (lf 17114325179) (lf 17114325179)) (lf 62129453998121) (lf 3211631)) (node (node (lf 127005875364007) (lf 9298113886230101524552) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 1098976173398310924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104933028021) (lf 1134992876326117404)) (node (node (lf 11879686313) (lf 725162012505718792) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 1071947978161569818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 115457138711701987074490430) (lf 1080977167783411747))) (node (node (node (lf 1207006483456327693) (lf 8855419032465845207080) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416622745) (lf 90170758299674) (lf 12416622745) (lf 12416622745)) (lf 17114587355) (lf 3375425)) (node (node (lf 12617777309) (lf 9298077847537477845046) (lf 12617777309) (lf 12617777309)) (node (lf 1548465) (lf 1157562556476244038) (lf 1548465) (lf 1548465)) (lf 8389238829) (lf 3449251)) (node (node (lf 101716168335525) (lf 9298140910026889052236) (lf 101716168335525) (lf 101716168335525)) (node (lf 14765654221) (lf 1107975676205760526) (lf 14765654221) (lf 14765654221)) (lf 140204444672183) (lf 918826688060915747)) (node (node (lf 133603213631667) (lf 88520752545804) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426780905495) (lf 8560090981101837107236) (lf 65426780905495) (lf 65426780905495)) (lf 3195139) (lf 1117024657037197347))) (node (node (node (lf 82209907429036952849072136) (lf 9298077842039919706156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548349) (lf 801730896981164065) (lf 1548349) (lf 1548349)) (lf 1810641) (lf 3162443)) (node (node (lf 122058542678175) (lf 9372062982216054931510) (lf 122058542678175) (lf 122058542678175)) (node (lf 178126521466949) (lf 801715503818178568) (lf 178126521466949) (lf 178126521466949)) (lf 1080995317645164718) (lf 702640709056036880)) (node (node (lf 12483674284) (lf 9371927887421373104206) (lf 12483674284) (lf 12483674284)) (node (lf 1071978771065200838) (lf 90162369609748) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 136905775554793) (lf 1080959575597105187)) (node (node (lf 134702859460787) (lf 141303216979980) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901657) (lf 9002812839971183280166) (lf 8120901657) (lf 8120901657)) (lf 3244303) (lf 8043699229632225706000))) (node (node (node (lf 47832447049751) (lf 7600977388355065577518) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 801732001794506790) (lf 16980091061) (lf 16980091061)) (lf 16443547813) (lf 3473761)) (node (node (lf 1315079681447600162) (lf 9371927876426256826426) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 126457663258823) (lf 97859890479116) (lf 126457663258823) (lf 126457663258823)) (lf 16443662547) (lf 711652306357305368)) (node (node (lf 16040583343) (lf 9150666044325327929434) (lf 16040583343) (lf 16040583343)) (node (lf 16174948497) (lf 9224110709665224228886) (lf 16174948497) (lf 16174948497)) (lf 1135045111048782010) (lf 1135009369000722467)) (node (node (lf 101717107957911) (lf 141299189956622) (lf 101717107957911) (lf 101717107957911)) (node (lf 8255135771) (lf 9076870038840868192306) (lf 8255135771) (lf 8255135771)) (lf 3359007) (lf 9372026939125384740892)))) (node (node (node (node (lf 92919001391241) (lf 9371783751342576058408) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639543) (lf 141304022384660) (lf 8120639543) (lf 8120639543)) (lf 14832803997) (lf 3506479)) (node (node (lf 972878685320454280) (lf 9150503893848021368884) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 1157533969039278148) (lf 12819226783) (lf 12819226783)) (lf 1621357445551554600) (lf 3375473)) (node (node (lf 126456052383911) (lf 9298276015816687157320) (lf 126456052383911) (lf 126456052383911)) (node (lf 22146564172) (lf 738672804676943886) (lf 22146564172) (lf 22146564172)) (lf 9298276040563618513108) (lf 810734797835231262)) (node (node (lf 16174686377) (lf 801729253485199368) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406084) (lf 1071954575231434778) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099197104318) (lf 963886874261880867))) (node (node (node (lf 43432789811215) (lf 9298239969427482083368) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 141298384551962) (lf 16711622809) (lf 16711622809)) (lf 14967038111) (lf 3178821)) (node (node (lf 120958896832669) (lf 8855364996966898057270) (lf 120958896832669) (lf 120958896832669)) (node (lf 1515681) (lf 1157560358258262098) (lf 1515681) (lf 1515681)) (lf 1957999) (lf 3219847)) (node (node (lf 128105521160359) (lf 9298276018015710412876) (lf 128105521160359) (lf 128105521160359)) (node (lf 7449747535) (lf 1071947978161569806) (lf 7449747535) (lf 7449747535)) (lf 140204310192311) (lf 1134999473395925027)) (node (node (lf 133053390684339) (lf 90170758299660) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609976631447) (lf 8781541981979301953572) (lf 122609976631447) (lf 122609976631447)) (lf 3285391) (lf 1144050653250650147))) (node (node (node (lf 114361021759633) (lf 8855364991469339918380) (lf 114361021759633) (lf 114361021759633)) (node (lf 8389107771) (lf 1157532867380150308) (lf 8389107771) (lf 8389107771)) (lf 2105553) (lf 3293515)) (node (node (lf 270361) (lf 8043699252721969889338) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 6567779555349635563528) (lf 125908377247941) (lf 125908377247941)) (lf 7584211049) (lf 783705503086960656)) (node (node (lf 11879686309) (lf 9298276019115222040654) (lf 11879686309) (lf 11879686309)) (node (lf 5436448785) (lf 882796790993436692) (lf 5436448785) (lf 5436448785)) (lf 2056315) (lf 981883680853491747)) (node (node (lf 9002857885867424759972) (lf 10804690958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384921) (lf 9224254833649393369126) (lf 14564384921) (lf 14564384921)) (lf 3490065) (lf 9372026932528314974224))) (node (node (node (lf 118208171548823) (lf 9371864819434403758126) (lf 118208171548823) (lf 118208171548823)) (node (lf 9298010295745849426076) (lf 1157540564095877158) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16577798375) (lf 3195235)) (node (node (lf 125906229502117) (lf 9298276008120105762874) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 97859890528268) (lf 57729259987013) (lf 57729259987013)) (lf 16577880243) (lf 981868287690563608)) (node (node (lf 3288719377) (lf 9372063002007264231514) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 8781451902290172985366) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792889672658288700) (lf 1080973869248479267)) (node (node (lf 105015642841255) (lf 141302814277646) (lf 105015642841255) (lf 105015642841255)) (lf 122060556427474) (lf 3309861) (lf 8043564129339985739806)))) (node (node (node (node (lf 92369178460297) (lf 9150503887250951602216) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825541145) (lf 747686058896179222) (lf 3825541145) (lf 3825541145)) (lf 1826911) (lf 3326259)) (node (node (lf 50031738740763) (lf 9150566944242804670516) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 1157559257807093828) (lf 516145) (lf 516145)) (lf 9150666052579048063176) (lf 3178869)) (node (node (lf 57727112241189) (lf 8855365009061525962828) (lf 57727112241189) (lf 57727112241189)) (node (lf 663629) (lf 91262015455246) (lf 663629) (lf 663629)) (lf 9298276040562678857908) (lf 927828389891694622)) (node (node (lf 32439284441139) (lf 1157555955245629448) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653364932) (lf 7748380198661611896868) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1056893) (lf 1080981565829988387))) (node (node (node (lf 1216014783430656015) (lf 7600842279266732589100) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11584834534455804051482) (lf 141301337702426) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 778329) (lf 3342661)) (node (node (lf 34636696870927) (lf 9150539923744552026166) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 1157560359734657128) (lf 2105505) (lf 2105505)) (lf 69826438094895) (lf 3416479)) (node (node (lf 6789194545579406164104) (lf 8043744299713359953998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197523471) (lf 891810587452260366) (lf 61028197523471) (lf 61028197523471)) (lf 9372063017957968232630) (lf 954857684640038947)) (node (node (lf 64324987412501) (lf 97867339808780) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 9224443983734231646244) (lf 135804116066455) (lf 135804116066455)) (lf 3416479) (lf 7526983229984559317008))) (node (node (node (lf 46731190542357) (lf 9298140892434703007788) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 1157559255659610148) (lf 8389107757) (lf 8389107757)) (lf 1892581) (lf 3227987)) (node (node (lf 1319065) (lf 8043708259921224646714) (lf 1319065) (lf 1319065)) (node (lf 125358554316997) (lf 8781451894593591590920) (lf 125358554316997) (lf 125358554316997)) (lf 132507191877809) (lf 954842291477176336)) (node (node (lf 61026049777679) (lf 9298239993616737894484) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 1044932977064558612) (lf 14027448525) (lf 14027448525)) (lf 69827243499579) (lf 981884780365135907)) (node (node (lf 30239992635415) (lf 90162369667086) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 9224443984833743274022) (lf 16711885001) (lf 16711885001)) (lf 3277079) (lf 9371657643955939688476))) (node (node (node (lf 117658348617879) (lf 9150512897748741242926) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228309039) (lf 1157559255793827878) (lf 4228309039) (lf 4228309039)) (lf 16040911047) (lf 3342691)) (node (node (lf 125356406538405) (lf 8855355999663247949896) (lf 125356406538405) (lf 125356406538405)) (node (lf 99135754527527676485877828) (lf 801731996492808204) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 2007157) (lf 774704900767768604)) (node (node (lf 7583703085) (lf 141302814277665) (lf 7583703085) (lf 7583703085)) (node (lf 133055269994707) (lf 891802890870751258) (lf 133055269994707) (lf 133055269994707)) (lf 1153060609204125884) (lf 981896874993221667)) (node (node (lf 135801968418967) (lf 141304022384654) (lf 135801968418967) (lf 135801968418967)) (lf 137453853434066) (lf 3326247) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 1122313) (lf 9372026940224896368670) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 91270269943828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369885) (lf 3391789)) (node (node (lf 13745439023113) (lf 9298239972726016966702) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 1157540564901183538) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3178861)) (node (node (lf 1324087980348203042) (lf 8855365006862502707272) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128106595147913) (lf 945853783786012684) (lf 128106595147913) (lf 128106595147913)) (lf 1675407239156768852) (lf 981870486713819164)) (node (node (lf 11879702697) (lf 141296371089416) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 1125990074983677978) (lf 46734814781461) (lf 46734814781461)) (lf 115457138711704186634747998) (lf 954876376337989667))) (node (node (node (lf 42333143965709) (lf 9150512894450206359592) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 1157555956185153558) (lf 12416639129) (lf 12416639129)) (lf 8523603999) (lf 3473719)) (node (node (lf 85837127663781805736280084) (lf 8043618185729653817398) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 1157555959406379078) (lf 1564833) (lf 1564833)) (lf 8389533773) (lf 3309943)) (node (node (lf 89464347790445215167578120) (lf 8855401037858544992332) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 120960239378628) (lf 945846087204503566) (lf 120960239378628) (lf 120960239378628)) (lf 69826975031351) (lf 1116979577059827742)) (node (node (lf 102816619602099) (lf 17247092748) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 7231925407792333471780) (lf 47834326425623) (lf 47834326425623)) (lf 2105593) (lf 1117012562409111587))) (node (node (node (lf 44531361898509) (lf 7600977387255553949740) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819325107) (lf 141304022384666) (lf 12819325107) (lf 12819325107)) (lf 2105567) (lf 3342663)) (node (node (lf 104464343359638) (lf 9150666024534118629430) (lf 104464343359638) (lf 104464343359638)) (node (lf 1459212463857270853) (lf 1157560360539963508) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 140203773452495) (lf 3506559)) (node (node (lf 1433773) (lf 8855419053356566134862) (lf 1433773) (lf 1433773)) (node (lf 122059751022790) (lf 1107983372787269646) (lf 122059751022790) (lf 122059751022790)) (lf 113643749955258445950812216) (lf 927837185984806947)) (node (node (lf 101716973740197) (lf 115459526115340) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120901719) (lf 7748434242956652068902) (lf 8120901719) (lf 8120901719)) (lf 3211529) (lf 8043564121643404345360))) (node (node (node (lf 30238650343447) (lf 9150404811357684154414) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 1157562554194542628) (lf 16980091067) (lf 16980091067)) (lf 15638241477) (lf 3318163)) (node (node (lf 1351717) (lf 9371909862027747311674) (lf 1351717) (lf 1351717)) (node (lf 179226167328839) (lf 91262015356940) (lf 179226167328839) (lf 179226167328839)) (lf 1153054011328954544) (lf 1134986279256350736)) (node (node (lf 16040468655) (lf 9372026971011221946454) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 8781388851895389683734) (lf 14027432081) (lf 14027432081)) (lf 1144052860663513306) (lf 963872580610506787)) (node (node (lf 93696104730989123407855654) (lf 91268122460174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8255135827) (lf 8781596032871411892274) (lf 8255135827) (lf 8255135827)) (lf 3277083) (lf 9371864809538799108124)))) (node (node (node (node (lf 40134926082057) (lf 8855274917277769089064) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655861) (lf 141303216979988) (lf 3825655861) (lf 3825655861)) (lf 14832853149) (lf 3408175)) (node (node (lf 828750302635278472) (lf 9298059832039456702516) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292335) (lf 1157559256599134258) (lf 12819292335) (lf 12819292335)) (lf 66527500509225) (lf 3244399)) (node (node (lf 100067236446375) (lf 8855419050058031251528) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443769480) (lf 1107983372787269644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905641074869) (lf 1144000075715076124)) (node (node (lf 11879686289) (lf 88519813054472) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 1098969576328445978) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204578889967) (lf 1117005965339246627))) (node (node (node (lf 1207006484530069517) (lf 9298140890235679752232) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622837) (lf 90168610816026) (lf 16711622837) (lf 16711622837)) (lf 14967070879) (lf 3408193)) (node (node (lf 14765260957) (lf 9371864823832450269238) (lf 14765260957) (lf 14765260957)) (node (lf 1548449) (lf 1157552661676752978) (lf 1548449) (lf 1548449)) (lf 200119438671948) (lf 3473785)) (node (node (lf 92919941079177) (lf 9150666036628746534988) (lf 92919941079177) (lf 92919941079177)) (node (lf 14765629636) (lf 1125990074983677966) (lf 14765629636) (lf 14765629636)) (lf 136905775308983) (lf 927833887449874467)) (node (node (lf 102266796671155) (lf 141297310679052) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804250415315) (lf 8781451909986754379812) (lf 135804250415315) (lf 135804250415315)) (lf 3219847) (lf 1135039055815114787))) (node (node (node (lf 82209907429036952849055752) (lf 9371864818334892130348) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 801730904430362660) (lf 4094124085) (lf 4094124085)) (lf 2105565) (lf 3195211)) (node (node (lf 999903581619609750) (lf 9372080996614564446262) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117111747322053) (lf 6567716504954852261896) (lf 117111747322053) (lf 117111747322053)) (lf 1144046262788145326) (lf 711647908310794256)) (node (node (lf 1417261) (lf 9150666037728258162766) (lf 1417261) (lf 1417261)) (node (lf 130856783569094) (lf 747687700647411732) (lf 130856783569094) (lf 130856783569094)) (lf 9445854497302812229816) (lf 1135002771930857507)) (node (node (lf 134702322573477) (lf 141303619682316) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384981) (lf 9224173768856100552742) (lf 14564384981) (lf 14564384981)) (lf 3293455) (lf 9371864802941729341456))) (node (node (node (lf 1252047977422454807) (lf 8043699246124900122670) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12684992669) (lf 1157522971909570598) (lf 12684992669) (lf 12684992669)) (lf 15369543845) (lf 3490145)) (node (node (lf 99517413531813) (lf 9150666026733141884986) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200129735) (lf 738672804676943884) (lf 126458200129735) (lf 126458200129735)) (lf 16443662515) (lf 900803493189935128)) (node (node (lf 1071961176731410598) (lf 9298239996915272777818) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 6567788570245471715350) (lf 1728595) (lf 1728595)) (lf 1144052310303523002) (lf 1144016568389681187)) (node (node (lf 135802102669491) (lf 107762944606222) (lf 135802102669491) (lf 135802102669491)) (lf 138003542139091) (lf 3408159) (lf 9372080982320913285148)))) (node (node (node (node (lf 110511187435657) (lf 7600959370658021179432) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639465) (lf 88520752578582) (lf 3825639465) (lf 3825639465)) (lf 16980353229) (lf 3195187)) (node (node (lf 32437673631771) (lf 9371864822732938641460) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 1157540566109143108) (lf 17114325167) (lf 17114325167)) (lf 128108608430249) (lf 3441009)) (node (node (lf 126456052433063) (lf 9372062992111659581512) (lf 126456052433063) (lf 126456052433063)) (node (lf 22146662476) (lf 747680004065902606) (lf 22146662476) (lf 22146662476)) (lf 9298276040563618513076) (lf 819741997224189982)) (node (node (lf 16174686353) (lf 1157532865501102088) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573217476) (lf 1098976173398310938) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445881518900173848766) (lf 1117009263874179107))) (node (node (node (lf 43433863553039) (lf 9372026945722454507560) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 97867339808794) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3195205)) (node (node (lf 1302559) (lf 9150512902146787754038) (lf 1302559) (lf 1302559)) (node (lf 2105529) (lf 1157562557281550418) (lf 2105529) (lf 2105529)) (lf 69826572574799) (lf 3244411)) (node (node (lf 128104447402121) (lf 9372062994310682837068) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731143) (lf 1098969576328445966) (lf 7449731143) (lf 7449731143)) (lf 135805189939383) (lf 837764092583575587)) (node (node (lf 133053390700723) (lf 141298250317836) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164807) (lf 9224263839749136498724) (lf 135804116164807) (lf 135804116164807)) (lf 3293443) (lf 1144052852273938467))) (node (node (node (lf 936845490254913672) (lf 9150512896649229615148) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094074925) (lf 1157533966891794468) (lf 4094074925) (lf 4094074925)) (lf 1712289) (lf 3490127)) (node (node (lf 270353) (lf 9298077849736501100602) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 6567788562548890320904) (lf 116561924391109) (lf 116561924391109)) (lf 7584211025) (lf 837748699420712976)) (node (node (lf 12684992677) (lf 9372062995410194464846) (lf 12684992677) (lf 12684992677)) (node (lf 7583965257) (lf 945847186716147732) (lf 7583965257) (lf 7583965257)) (lf 69827377979483) (lf 1135006070465789987)) (node (node (lf 1098981675520925874) (lf 88520752545806) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14564368585) (lf 9076689888258703278118) (lf 14564368585) (lf 14564368585)) (lf 3178773) (lf 7600770210677578252312))) (node (node (node (lf 118209782161559) (lf 7896134300734210031662) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 1157552658723962918) (lf 4228341815) (lf 4228341815)) (lf 15638257863) (lf 3228003)) (node (node (lf 98967590600869) (lf 9372062984415078187066) (lf 98967590600869) (lf 98967590600869)) (node (lf 40136939708425) (lf 747687700647411724) (lf 40136939708425) (lf 40136939708425)) (lf 16846315731) (lf 1080947480969109528)) (node (node (lf 7583703087) (lf 9298276037806919712880) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 9002812831175090257942) (lf 120410953392339) (lf 120410953392339)) (lf 1153060609606975676) (lf 1135017065582231587)) (node (node (lf 105015642841239) (lf 141303216979982) (lf 105015642841239) (lf 105015642841239)) (lf 1126021967399051474) (lf 3326245) (lf 7600869293167915466782)))) (node (node (node (node (lf 109961364504713) (lf 9298077839840896450600) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639529) (lf 1157516373765963798) (lf 8120639529) (lf 8120639529)) (lf 6376087639) (lf 3391797)) (node (node (lf 1270046982769180699) (lf 9298140896832749518900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 96718788214909369626001440) (lf 1157560357318737988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9150666052579048063144) (lf 3277173)) (node (node (lf 57727112241161) (lf 9150512914241415659596) (lf 57727112241161) (lf 57727112241161)) (node (lf 630853) (lf 97859890528270) (lf 630853) (lf 630853)) (lf 2023543) (lf 954849988058570782)) (node (node (lf 11289668611578937106466) (lf 1157559253780561928) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1098999269854716100) (lf 8781397866791225835556) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 1056889) (lf 1117010363385823267))) (node (node (node (lf 1216014783430770703) (lf 8855220876281263800364) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11585104751533025091634) (lf 141302814277658) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 106390194915959185433296928) (lf 3211591)) (node (node (lf 86440483642843358226989070) (lf 9371900852629469298742) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9445588753034933305504) (lf 1157562558757945448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1648379043718479918) (lf 3441021)) (node (node (lf 8560118009301034123428) (lf 8855401038958056620110) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929432590) (lf 945853783786012686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372063017957162926262) (lf 981879282806915107)) (node (node (lf 64324987297813) (lf 141299189956620) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 9076897052742051069988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251) (lf 8043492064049366286352))) (node (node (node (lf 46732801187861) (lf 9150666019036560490540) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 1157560355171254308) (lf 8389107741) (lf 8389107741)) (lf 1990885) (lf 3277139)) (node (node (lf 1319057) (lf 9298086856935755857978) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9002812823478508863496) (lf 1630279) (lf 1630279)) (lf 1153054011731804368) (lf 963849490866135056)) (node (node (lf 61027123585039) (lf 9372026969911710318676) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027448521) (lf 1071954575231434772) (lf 14027448521) (lf 14027448521)) (lf 1702428837122097210) (lf 1116992771199516707)) (node (node (lf 65424633258023) (lf 90170758299662) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564270233) (lf 9224471006431507546150) (lf 14564270233) (lf 14564270233)) (lf 3293463) (lf 7527046286976412385308))) (node (node (node (lf 117659959230615) (lf 9298086850338686091310) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309023) (lf 1157560355305472038) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 3178857)) (node (node (lf 125356406571173) (lf 9150503904843137646664) (lf 125356406571173) (lf 125356406571173)) (node (lf 99135164195684672269221896) (lf 882796790993436684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68727597867093) (lf 837755296490479644)) (node (node (lf 3288670225) (lf 141303619682337) (lf 3288670225) (lf 3288670225)) (node (lf 133055538430163) (lf 945846087204503578) (lf 133055538430163) (lf 133055538430163)) (lf 2089087) (lf 1080976068271767587)) (node (node (lf 105015642742935) (lf 88520752545812) (lf 105015642742935) (lf 105015642742935)) (lf 6241869901) (lf 3375401) (lf 8043708244528061857822))))) (node (node (node (node (node (lf 22541666230281) (lf 9372080983420424912926) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653869361651925142) (lf 97867339808788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853205) (lf 3457325)) (node (node (lf 84628054252200188107210772) (lf 9372026949020989390894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 1157552659529269298) (lf 12819325111) (lf 12819325111)) (lf 66528037642313) (lf 3244397)) (node (node (lf 100617059377319) (lf 9150512912042392404040) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 1044932977064558604) (lf 128106595131529) (lf 128106595131529)) (lf 1675407239156768820) (lf 1080949679992365084)) (node (node (lf 11879702673) (lf 88519813005320) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 801731996492808218) (lf 64327135158293) (lf 64327135158293)) (lf 115457138711704186634616894) (lf 963883575726948387))) (node (node (node (lf 42334217707533) (lf 8855392010868080934952) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 1157560354231730198) (lf 16711622839) (lf 16711622839)) (lf 14967070935) (lf 3522871)) (node (node (lf 85837127663781805736280076) (lf 9297996782744185028662) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 1157559257941311558) (lf 2105535) (lf 2105535)) (lf 8389533741) (lf 3408249)) (node (node (lf 89464347826477860678565896) (lf 9371909871923351961676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120960239378628) (lf 1071946878649925646) (lf 120960239378628) (lf 120960239378628)) (lf 1684412239320891446) (lf 1134993975837745182)) (node (node (lf 133602945179827) (lf 10804690956) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003799) (lf 7305712384087305895972) (lf 65426781003799) (lf 65426781003799)) (lf 2105585) (lf 1135026961187029027))) (node (node (node (lf 26939175854089) (lf 8043699245025388494892) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845856947) (lf 747687700647411745) (lf 16845856947) (lf 16845856947)) (lf 1826977) (lf 3408201)) (node (node (lf 122056529404054) (lf 9372026953419035902006) (lf 122056529404054) (lf 122056529404054)) (node (lf 178125984563269) (lf 1157562559563251828) (lf 178125984563269) (lf 178125984563269)) (lf 1144046262788341966) (lf 3539327)) (node (node (lf 1532077) (lf 9150566958536455831630) (lf 1532077) (lf 1532077)) (node (lf 130855844044998) (lf 1125997771565187086) (lf 130855844044998) (lf 130855844044998)) (lf 113643749955258445145505848) (lf 963865983540641827)) (node (node (lf 134702591025331) (lf 141301337702412) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901717) (lf 8560090982201348735014) (lf 8120901717) (lf 8120901717)) (lf 3178765) (lf 7600896307069098344464))) (node (node (node (lf 47830836387863) (lf 9371765740242601426990) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 801731996492808225) (lf 12685058221) (lf 12685058221)) (lf 15638241445) (lf 3375457)) (node (node (lf 1315075283132653602) (lf 8855419042361449857082) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 118211393167559) (lf 97859890429964) (lf 118211393167559) (lf 118211393167559)) (lf 16577896691) (lf 1143993478645309456)) (node (node (lf 12819226791) (lf 9298276023513268551766) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 9002749780780306956310) (lf 16174948553) (lf 16174948553)) (lf 1144052860663513274) (lf 981886979388424227)) (node (node (lf 93696104730988573316399126) (lf 141298384551950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586587) (lf 8781695112063214223410) (lf 6107586587) (lf 6107586587)) (lf 3293467) (lf 8043708243428550230044)))) (node (node (node (node (lf 1188989886728896521) (lf 9150422822457658785832) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825655849) (lf 141303619682324) (lf 3825655849) (lf 3825655849)) (lf 14832804045) (lf 3440943)) (node (node (lf 972878685320454294) (lf 7600977391653600460852) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819292319) (lf 1157560356110778418) (lf 12819292319) (lf 12819292319)) (lf 1621361844068098120) (lf 3285391)) (node (node (lf 1035927981531660455) (lf 9298239987019668127816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443753096) (lf 1125997771565187084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104664461493) (lf 774706000279396382)) (node (node (lf 16174686381) (lf 747686057956655112) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 1125991174495322138) (lf 121510330785989) (lf 121510330785989)) (lf 9445881521099734106302) (lf 1135020364117164067))) (node (node (node (lf 1207006484530167821) (lf 9371927866530652176424) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416524441) (lf 141298250317850) (lf 12416524441) (lf 12416524441)) (lf 14967038159) (lf 3440961)) (node (node (lf 120958896832669) (lf 7896134305132256542774) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105533) (lf 1157555960211685458) (lf 2105533) (lf 2105533)) (lf 200118633070636) (lf 3506553)) (node (node (lf 128104447402149) (lf 9298239989218691383372) (lf 128104447402149) (lf 128104447402149)) (node (lf 120960239378628) (lf 801731996492808206) (lf 120960239378628) (lf 120960239378628)) (lf 135805995245751) (lf 981877083783626787)) (node (node (lf 1089973376620331187) (lf 10804740108) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609976631495) (lf 9076599815166644076580) (lf 122609976631495) (lf 122609976631495)) (lf 3227907) (lf 1144046255204073507))) (node (node (node (lf 96767761850504) (lf 7896134299634698403884) (lf 96767761850504) (lf 96767761850504)) (node (lf 4094124077) (lf 801730902282879012) (lf 4094124077) (lf 4094124077)) (lf 1777873) (lf 3244363)) (node (node (lf 270367) (lf 8855337977568157040698) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 801715503818293256) (lf 125907840344261) (lf 125907840344261)) (lf 1144045712428351662) (lf 756683904920084496)) (node (node (lf 3020201997) (lf 9298239990318203011150) (lf 3020201997) (lf 3020201997)) (node (lf 7583965263) (lf 1125990074983677972) (lf 7583965263) (lf 7583965263)) (lf 9445854497302006923448) (lf 1144009971319816227)) (node (node (lf 134702591025317) (lf 141303753916428) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 7748515307749944885286) (lf 14564384969) (lf 14564384969)) (lf 3408145) (lf 8043708236831480463376))) (node (node (node (lf 1252047979033116695) (lf 8855355985369596788782) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091053) (lf 1157532867514368038) (lf 16980091053) (lf 16980091053)) (lf 1099005867796758692) (lf 3514795)) (node (node (lf 125905692598437) (lf 9298239979323086733370) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200178887) (lf 801723200399654924) (lf 126458200178887) (lf 126458200178887)) (lf 16846348531) (lf 918817891967852568)) (node (node (lf 1450033) (lf 9372026973210245202010) (lf 1450033) (lf 1450033)) (node (lf 185823237144659) (lf 8781397859094644441110) (lf 185823237144659) (lf 185823237144659)) (lf 2072701) (lf 918844280247222307)) (node (node (lf 101717107859607) (lf 141300398063630) (lf 101717107859607) (lf 101717107859607)) (lf 138003676356819) (lf 3490079) (lf 7527046288075924013086)))) (node (node (node (node (lf 110512261177481) (lf 9371846801737359360040) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639449) (lf 738678859641421846) (lf 3825639449) (lf 3825639449)) (lf 14832738461) (lf 3277107)) (node (node (lf 50029859676187) (lf 8043708256622689763380) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 1157552660737228868) (lf 17114325151) (lf 17114325151)) (lf 128108474212521) (lf 3457393)) (node (node (lf 1384489) (lf 7822347340931912024140) (lf 1384489) (lf 1384489)) (node (lf 22146662478) (lf 801723200399654926) (lf 22146662478) (lf 22146662478)) (lf 9298276040563618382004) (lf 837756396002107422)) (node (node (lf 8855234388183685070992) (lf 1157540562082611208) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098999269854716114) (lf 6567788577942053109796) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105473) (lf 1135023662652096547))) (node (node (node (lf 43433863667727) (lf 9298275998224501112872) (lf 43433863667727) (lf 43433863667727)) (node (lf 67624059232283) (lf 141299189956634) (lf 67624059232283) (lf 67624059232283)) (lf 14966972575) (lf 3227973)) (node (node (lf 17044242358287) (lf 9298086854736732602422) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 1157555961688080488) (lf 1450145) (lf 1450145)) (lf 69826572574767) (lf 3309947)) (node (node (lf 101716168319113) (lf 9372081008709192351820) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 1107976775717404686) (lf 5302181903) (lf 5302181903)) (lf 9372063017957968363734) (lf 918828887084204067)) (node (node (lf 1482805) (lf 91270269943820) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9224317882944665042980) (lf 118211661586583) (lf 118211661586583)) (lf 3318163) (lf 7600761199080276983824))) (node (node (node (lf 936845490254913672) (lf 9371873825534146887724) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8389107765) (lf 1157552658589745188) (lf 8389107765) (lf 8389107765)) (lf 9445732885817342951584) (lf 3162451)) (node (node (lf 1319071) (lf 9371864826031473524794) (lf 1319071) (lf 1319071)) (node (lf 125358017413317) (lf 7748434226463977652232) (lf 125358017413317) (lf 125358017413317)) (lf 7584161873) (lf 918813493921341456)) (node (node (lf 103365905588388) (lf 9372081009808703979598) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436416017) (lf 1098969576328445972) (lf 5436416017) (lf 5436416017)) (lf 69827377979451) (lf 918834384642424867)) (node (node (lf 1098981675520925860) (lf 10804740110) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885013) (lf 9002956955159259398182) (lf 16711885013) (lf 16711885013)) (lf 3211543) (lf 9371864807339775852568))) (node (node (node (lf 118209782210711) (lf 8043708253324154880046) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341807) (lf 1071947978161569825) (lf 4228341807) (lf 4228341807)) (lf 15638257831) (lf 3260771)) (node (node (lf 1026919682631073957) (lf 9372080998813587701818) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57730333745223) (lf 801730896981164044) (lf 57730333745223) (lf 57730333745223)) (lf 16846315699) (lf 1134990677302861848)) (node (node (lf 3288703017) (lf 9372063014101892137072) (lf 3288703017) (lf 3288703017)) (node (lf 133605361361107) (lf 747687700647411738) (lf 133605361361107) (lf 133605361361107)) (lf 9445872513900345000124) (lf 927853678659469347)) (node (node (lf 100617327796375) (lf 141303619682318) (lf 100617327796375) (lf 100617327796375)) (lf 137453853442267) (lf 3211559) (lf 9371783745845017919518)))) (node (node (node (node (lf 109962438246537) (lf 9371864816135868874792) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639513) (lf 1157522970835828758) (lf 8120639513) (lf 8120639513)) (lf 8523604059) (lf 3359031)) (node (node (lf 1270064574955225115) (lf 9371927873127721943092) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564861) (lf 1157562556342026308) (lf 1564861) (lf 1564861)) (lf 8855486620552901755048) (lf 3211639)) (node (node (lf 57727112224777) (lf 9298086866831360507980) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167947789) (lf 747687700647411726) (lf 5167947789) (lf 5167947789)) (lf 69827109511255) (lf 963857187447529502)) (node (node (lf 1378131176279400482) (lf 1157560353292206088) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1761367) (lf 9002758795676143108132) (lf 1761367) (lf 1761367)) (lf 1056881) (lf 1135024762163740707))) (node (node (node (lf 1187857) (lf 9297942734051098345516) (lf 1187857) (lf 1187857)) (node (lf 12685107379) (lf 141303216979994) (lf 12685107379) (lf 12685107379)) (lf 1827037) (lf 3227975)) (node (node (lf 86441664234464075638292494) (lf 9298122883533751631926) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 1157559260625666158) (lf 1613893) (lf 1613893)) (lf 1648386740299874350) (lf 3359103)) (node (node (lf 8560118009301034123400) (lf 9150548944137946316878) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405666967751) (lf 1044932977064558606) (lf 131405666967751) (lf 131405666967751)) (lf 9372058511608756486326) (lf 1080958476085461027)) (node (node (lf 93089501971846011145191444) (lf 107762944606220) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 9224480012531250675748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023) (lf 8855193839290336739344))) (node (node (node (lf 1243022086335823893) (lf 9372026947921477763116) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107381) (lf 1125990074983677985) (lf 12685107381) (lf 12685107381)) (lf 1990887) (lf 3293523)) (node (node (lf 303139) (lf 9371873833230728282170) (lf 303139) (lf 303139)) (node (lf 1468220762757857351) (lf 9076599799773481287688) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1153054011731804336) (lf 981863889644052496)) (node (node (lf 11142112670088899641358) (lf 9150566962934502342742) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948559) (lf 1107983372787269652) (lf 16174948559) (lf 16174948559)) (lf 1702429936633724986) (lf 1135007169977434147)) (node (node (lf 65424633258007) (lf 90168610816014) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711884953) (lf 8560181060790966075442) (lf 16711884953) (lf 16711884953)) (lf 3408153) (lf 7600842270470639566876))) (node (node (node (lf 963870386419859607) (lf 9150548926545760272430) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341879) (lf 1157562554328760358) (lf 8523341879) (lf 8523341879)) (lf 16577781959) (lf 3211625)) (node (node (lf 1368103) (lf 9298077857433082495048) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 1098969576328445964) (lf 128106595147973) (lf 128106595147973)) (lf 68727597867061) (lf 918820090991108124)) (node (node (lf 7583703081) (lf 88519812939784) (lf 7583703081) (lf 7583703081)) (node (lf 133055538446547) (lf 1071946878649925658) (lf 133055538446547) (lf 133055538446547)) (lf 69827243729007) (lf 1117004865827602467)) (node (node (lf 135802505322663) (lf 10804740116) (lf 135802505322663) (lf 135802505322663)) (lf 8389369947) (lf 3424553) (lf 8855364983772758523934))))) (node (node (node (node (node (lf 40133852274697) (lf 7379535391378320605224) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651826838) (lf 141301337702420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853197) (lf 3506477)) (node (node (lf 84628054252200188107210760) (lf 9372062977818008420398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 1071954575231434785) (lf 12819325087) (lf 12819325087)) (lf 66528037642281) (lf 3309933)) (node (node (lf 127005338443943) (lf 9371873840927309676616) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262142083443769540) (lf 1071954575231434764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 134706483601589) (lf 1116978477548199964)) (node (node (lf 16174686383) (lf 141296371138568) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 945847186716147738) (lf 64327135043605) (lf 64327135043605)) (lf 115457138711704186097745982) (lf 981897974504865827))) (node (node (node (lf 42334217805837) (lf 9371909852132142661672) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 1157562553255018518) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 3391803)) (node (node (lf 85837127663781805736230924) (lf 9150503894947532996662) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 1157560357452955718) (lf 1548473) (lf 1548473)) (lf 7583932461) (lf 3424633)) (node (node (lf 97318121824421) (lf 8855419052257054507084) (lf 97318121824421) (lf 97318121824421)) (node (lf 13960323268) (lf 1098968476816801806) (lf 13960323268) (lf 13960323268)) (lf 1684415537855774774) (lf 1144001175226703902)) (node (node (lf 133603213615283) (lf 17247141900) (lf 133603213615283) (lf 133603213615283)) (node (lf 65427317907527) (lf 7748434241857140441124) (lf 65427317907527) (lf 65427317907527)) (lf 3187075) (lf 1144034160575987747))) (node (node (node (lf 82209907429036952849072140) (lf 9150503889449974857772) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261234) (lf 747687706754334756) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1810649) (lf 3457353)) (node (node (lf 999903581619609750) (lf 9298276005921082507318) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 178126521434181) (lf 1157562559697469558) (lf 178126521434181) (lf 178126521434181)) (lf 1144046262788341934) (lf 684626310546522128)) (node (node (lf 1532079) (lf 9298140911126400680014) (lf 1532079) (lf 1532079)) (node (lf 130856783577295) (lf 738672804676943892) (lf 130856783577295) (lf 130856783577295)) (lf 113643749955257345633878072) (lf 981880382318559267)) (node (node (lf 103915996995749) (lf 141302814277644) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 8781451911086266007590) (lf 8120901705) (lf 8120901705)) (lf 3211535) (lf 7600977371862391160848))) (node (node (node (lf 47832447000599) (lf 7600959373956556062766) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 801732003941990438) (lf 12685058205) (lf 12685058205)) (lf 16443547845) (lf 3408225)) (node (node (lf 1315079681179164706) (lf 9150566947541339553850) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127008023109831) (lf 91262015406092) (lf 127008023109831) (lf 127008023109831)) (lf 16846332147) (lf 702645107102547992)) (node (node (lf 16040452263) (lf 9372062999808240975958) (lf 16040452263) (lf 16040452263)) (node (lf 14027399313) (lf 9076536757075279380502) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666) (lf 1080966172666970147)) (node (node (lf 101717107957927) (lf 97867339808782) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 9076843017243103920178) (lf 67626072694811) (lf 67626072694811)) (lf 3391773) (lf 9371927859933582409756)))) (node (node (node (node (lf 1188989886728962057) (lf 9297996775047603634216) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655833) (lf 141303753916436) (lf 3825655833) (lf 3825655833)) (lf 16980353237) (lf 3457327)) (node (node (lf 7969822190145161576584) (lf 8855355988668131672116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 1157562555134066738) (lf 17114325175) (lf 17114325175)) (lf 1621361844068098088) (lf 3309935)) (node (node (lf 126455515512999) (lf 9372026963314640552008) (lf 126455515512999) (lf 126455515512999)) (node (lf 181425459019852) (lf 90162369560590) (lf 181425459019852) (lf 181425459019852)) (lf 139104664330421) (lf 783713199668355102)) (node (node (lf 11879653521) (lf 1157516372826439688) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 1044932977064558618) (lf 134704470319301) (lf 134704470319301)) (lf 9445881521099733975230) (lf 1144027563506122787))) (node (node (node (lf 25840603766799) (lf 9150666016837537234984) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 91270269943834) (lf 16711622825) (lf 16711622825)) (lf 17114587351) (lf 3473729)) (node (node (lf 120958896832669) (lf 8043708257722201391158) (lf 120958896832669) (lf 120958896832669)) (node (lf 1515697) (lf 1157559258746617938) (lf 1515697) (lf 1515697)) (lf 200119438377004) (lf 3187075)) (node (node (lf 97318121824393) (lf 9372026965513663807564) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 891803990382395406) (lf 1695823) (lf 1695823)) (lf 140204310323383) (lf 1080956277062172707)) (node (node (lf 133053122248883) (lf 17247191052) (lf 133053122248883) (lf 133053122248883)) (node (lf 135804653068499) (lf 9224173767756588924964) (lf 135804653068499) (lf 135804653068499)) (lf 3252619) (lf 1135043453861691427))) (node (node (node (lf 114359947894920) (lf 8043708252224643252268) (lf 114359947894920) (lf 114359947894920)) (node (lf 4094124061) (lf 1157522971775352868) (lf 4094124061) (lf 4094124061)) (lf 2105561) (lf 3260747)) (node (node (lf 270365) (lf 7600977394952135344186) (lf 270365) (lf 270365)) (node (lf 125908377215173) (lf 6125057697579801018376) (lf 125908377215173) (lf 125908377215173)) (lf 1974385) (lf 774698303698001936)) (node (node (lf 11068316686594672459788) (lf 9372026966613175435342) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465169) (lf 801731996492808212) (lf 5436465169) (lf 5436465169)) (lf 9445854496202495295672) (lf 918833285130780707)) (node (node (lf 846777897163571364) (lf 141304022384652) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711885015) (lf 9002893904764476096550) (lf 16711885015) (lf 16711885015)) (lf 3440913) (lf 8855364976076177129488))) (node (node (node (lf 100615985504407) (lf 9298077843139431333934) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 1157533967026012198) (lf 16980091037) (lf 16980091037)) (lf 16040927463) (lf 3162467)) (node (node (lf 125906229469349) (lf 9372026955618059157562) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 91262015455244) (lf 1646665) (lf 1646665)) (lf 16577880275) (lf 954846689523687448)) (node (node (lf 3288719401) (lf 9298276025712291807322) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 8560090973405255712790) (lf 185823505580115) (lf 185823505580115)) (lf 8389615733) (lf 981894675969933347)) (node (node (lf 135802102669479) (lf 141300532297742) (lf 135802102669479) (lf 135802102669479)) (lf 1126021967399051474) (lf 3178789) (lf 7600842271570151194654)))) (node (node (node (node (lf 110512261243017) (lf 8855355982071061905448) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639541) (lf 738672810918182934) (lf 8120639541) (lf 8120639541)) (lf 16980353181) (lf 3309875)) (node (node (lf 50031738724379) (lf 8855364995867386429492) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 1157555959272161348) (lf 516157) (lf 516157)) (lf 132506789159081) (lf 3482023)) (node (node (lf 22542605918217) (lf 8043708269816829296716) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 90162369609742) (lf 1679437) (lf 1679437)) (lf 9298262528114529304756) (lf 918821190502735902)) (node (node (lf 1466419) (lf 1157552656710696968) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 7305658340891777351716) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1056895) (lf 981902372551442467))) (node (node (node (lf 1216014782356914191) (lf 9372062974519473537064) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67623924949019) (lf 141300532297754) (lf 67623924949019) (lf 67623924949019)) (lf 17114587295) (lf 3293509)) (node (node (lf 34636696870935) (lf 9371873831031705026614) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 1157559260223012968) (lf 2105521) (lf 2105521)) (lf 62129856700463) (lf 3391869)) (node (node (lf 128104447385737) (lf 8855392031758801862734) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731087) (lf 1125991174495322126) (lf 7449731087) (lf 7449731087)) (lf 9372063017957968363702) (lf 927836086473162787)) (node (node (lf 64324987412517) (lf 141298384551948) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 9076870031144286797860) (lf 135804116164759) (lf 135804116164759)) (lf 3350935) (lf 8043483056850111528976))) (node (node (node (lf 29139004497941) (lf 8855419034664868462636) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 1157555957124677668) (lf 4094009373) (lf 4094009373)) (lf 2900002) (lf 3195219)) (node (node (lf 1319069) (lf 7896134307331279798330) (lf 1319069) (lf 1319069)) (node (lf 125358554284229) (lf 8560090965708674318344) (lf 125358554284229) (lf 125358554284229)) (lf 111225898279995991730552880) (lf 927820693310300176)) (node (node (lf 1433647) (lf 9298140914424935563348) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1125991174495322132) (lf 7583965201) (lf 7583965201)) (lf 68727731871803) (lf 927841584031383587)) (node (node (lf 1499191) (lf 17247191054) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 9224317884044176670758) (lf 14564368537) (lf 14564368537)) (lf 3227927) (lf 9372026936926361485336))) (node (node (node (lf 100066162573463) (lf 8855364992568851546158) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341791) (lf 1157555957258895398) (lf 4228341791) (lf 4228341791)) (lf 16577847527) (lf 3309923)) (node (node (lf 125355869667493) (lf 7600977402648716738632) (lf 125355869667493) (lf 125355869667493)) (node (lf 57729259970569) (lf 1125990074983677964) (lf 57729259970569) (lf 57729259970569)) (lf 16309182643) (lf 711654505380560924)) (node (node (lf 3288702993) (lf 9372081028500401651824) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 801730896981164058) (lf 119861130461395) (lf 119861130461395)) (lf 1153060609606779068) (lf 954875276826345507)) (node (node (lf 135801968418983) (lf 141303753916430) (lf 135801968418983) (lf 135801968418983)) (lf 137453719216338) (lf 3309863) (lf 7600977379558972555294)))) (node (node (node (node (lf 109962438312073) (lf 7896134297435675148328) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639157) (lf 1157533965952270358) (lf 12416639157) (lf 12416639157)) (lf 6376054815) (lf 3408183)) (node (node (lf 1270064576834289691) (lf 9298239976024551850036) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564857) (lf 1157540566243360838) (lf 1564857) (lf 1564857)) (lf 9150666052579047833768) (lf 3252619)) (node (node (lf 89462576903014139050622984) (lf 8855392030659290234956) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 630797) (lf 801730896981164046) (lf 630797) (lf 630797)) (lf 69827109511223) (lf 981871586225446942)) (node (node (lf 1378133375302656034) (lf 1157562552315494408) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65427317907539) (lf 9076545771971115532324) (lf 65427317907539) (lf 65427317907539)) (lf 2105599) (lf 1144031961552699427))) (node (node (node (lf 9346855575561) (lf 9371729710346070769708) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393267) (lf 141303619682330) (lf 138001394393267) (lf 138001394393267)) (lf 1827033) (lf 3260743)) (node (node (lf 86441664369572614550798358) (lf 9150566945342316298294) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 1157560360137310318) (lf 46734412161093) (lf 46734412161093)) (lf 140203907735727) (lf 3383707)) (node (node (lf 8560118009301034107016) (lf 9298122896727891165262) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131406606491847) (lf 1071954575231434766) (lf 131406606491847) (lf 131406606491847)) (lf 2039929) (lf 1135001672419213347)) (node (node (lf 93091568025198314593337380) (lf 141300398063628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 7231925408891845099558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795) (lf 8043555114444149587984))) (node (node (node (lf 1243039680132513813) (lf 9372080991117006307372) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107373) (lf 1125990077601628196) (lf 12685107373) (lf 12685107373)) (lf 16242229476) (lf 3391829)) (node (node (lf 319523) (lf 8043744288718243676218) (lf 319523) (lf 319523)) (node (lf 179225630408775) (lf 9224173752363426136072) (lf 179225630408775) (lf 179225630408775)) (lf 1153054011731607728) (lf 1080943082922598416)) (node (node (lf 11142328850567662002214) (lf 9298140915524447191126) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027448465) (lf 6125057705276382412822) (lf 14027448465) (lf 14027448465)) (lf 140204713140443) (lf 918836583665713187)) (node (node (lf 65424633159703) (lf 141298250317838) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 8781541989675883348018) (lf 1794139) (lf 1794139)) (lf 3195163) (lf 9371783744745506291740))) (node (node (node (lf 117659959279767) (lf 9371909855430677545006) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228243487) (lf 1157532868319674418) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 3228009)) (node (node (lf 1324083581899038754) (lf 9371864833728054919240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 110514274869385) (lf 1125991174495322124) (lf 110514274869385) (lf 110514274869385)) (lf 66528305913909) (lf 927827290380066844)) (node (node (lf 7583703057) (lf 141296371073032) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 1098968476816801818) (lf 1744981) (lf 1744981)) (lf 69827243663455) (lf 1135019264605519907)) (node (node (lf 135801968320663) (lf 90170758299668) (lf 135801968320663) (lf 135801968320663)) (lf 8389369941) (lf 3457321) (lf 9371873817837565493278))))))
set_option maxRecDepth 524288 in
private def p21606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18aa1ecc3d90a99316e04f86590bc31a7c2f04c4988c60b5a622c4f5036526c64d989b10575297e52f8a630575310e06c8a35089e0aea61fc26503120aea61dc46b0645022e06c808a818703540614413882615e261cc403095d30c627a845e982703641ed808e946b0364047495581aa0a1c06145c78b8e1ac432548f78b6a1962464c69f0b9116262cb84210b111ace34f86b2911311a422f487189e2117a341c6af0d05214e62580fe8bb31a342ec480d8b4a16842cf8955096a2532405c5a50b42167c4448885094621c2403c5a50b4620344038485101519362778c3e833716842cf8c57033517e633186408b6f16dc2fc46438bf2185e17185b70c85066e0cd80fd0b42167c22584430c2e13b423b8563187e0fc230bc19b01fa16942d0859f0896110c15c82b3054a080c326845908b6131426385630aca0cbc0ab83df046603244298617146a27a41f888bb143a22fe05a809f0076177c45ec6b10b8d214e152864d01fa0acc1018a8d08860a9415c80c9033616842cf845b0aca08cc2b183df0b4a11642638157098a037c4298c4511762ac462c8c30917711442218343076a01fa326c19b0b4a16842cf864d098a132c22e81470ac922e619a8c2290a7037c60981028c9b19340cd80df0b4a16842cf832f10a6159c2b1823308ba13cc26381570c2e2ac452088b787ca308a30bc0df03b630e430b486581be16942d1849909360bbc08a82df01fe190433185f690a7066c228844b08860fc4279845f108311e41a1464d83361934273885308be11e44204853833616842cf864d09ce158c2d185110b4a131423c846f13d22a145408451089e112c22183f1071e0cd453f830706460bc418d88f68c9b2a340cd80df0b4a168c2d0859f1516193454184f30ac615941ef845f08f211bc5408a850a822104265814113d20cd460e8853094e252a420c45108860d0a326c64d06d61a76225844307e119761d0865785c60dc431d86b10cad19360cd80df0b4a16842cf856308ba1314197869d184516d634f864c833716842cf819b0ace158c22d845d09ce13b427984f50466037c2da8a8318862ac22dac0df189e16d230bc0df187516d62da86171516076c56146178c2e076c52083e51891185e2d1859f151a1a741b885210a4625c22dac2330b6a0a9407e82b30406037c32e861706e230ac34ec3e5146919762d185a1151a2b0c52083e5117e315446046178b4a16842cf86171192147446288b7119612dc4328141094a210230bc45108860d1a2dac0fd054a0acc10180df0b462a245568abd157e076c0d086130c2e16ac2da869d0cba22e445d839d07422a8c17582fd18022ad42a088be91772ab455f85a50b46168422784430a4a0db42a084fb156a22f424c82fd077522e65568abd0b46167c227844b07222a5c1c0836d1172147445d4c598b6230ba2f9c5b70be5315e27a82450ac9174e35785d28337112c221819b07e122c625c84b5116106e60dc8a0a98ab13f427d819f18360dba629c6630cb9313e627845698a3115c1b78c4f8cea3136346865a919316942d1859f1192230c25988b29897115c2fa86b10ce131261b78385141d30c62d185a10c2a196c0cf836f036a0dfc28a8ac318620e0452d846b153530f61b881a118371974331861683370f7c07e80df0b42167c2798565046609140cd8c3f187a306c6058c2b188b076c0ec4c1b98360c546228c47957e0ccc5534c4581be310e0ed8c2b88ae30ac0d04c41865e0bb261fc5a30b3e0acc15285350a6e0edc100419b8b42167c2798565048a066c61ec3df01be28044dd4c138bea16ac30981a0833713cc2d0859f0aca09140cd4a01863e30720cdc19b182608cc500845905660ab40e98c35828a03ea0cdcc130466280422c85a30b4214442898373033630d202fc0a100bd30e60818bf50c2530d622c814501ed066e0da823301be168c2cf84510886045461a8347187214e40eb8c3d033530e606f8c3903b6067461ec6130b5617d40804c398896114419489f7139a0cdc0ac831f10d130d611980df02ae03fc2fa85ab0c26067a0ecc1d91449280622c80df1866280461a8c39158630ee0ed81a0987303f42d2845108860adc159847d08e20d04552813b183e2adc19984d1104130be33a84569403115c33a85b10c2a30bc6188a00986f1abc2f74c359856115a619c5a30b420acc15681cf0a2530c60db819e8b8b1abc2e24bf797ee1932609ca8904660f7c06f8a0b08b2168c2d08c2f157a14441bf838f18262a5a617c1b908ae30b60cf8c2b8cea1a3430a45ad8d3e16b2443c523110d30a62918c278a42254a612c5a30b42072c2894c238b5e0c52441cc21062920f62d285a1110620f2610c6630ca1307e52c8119156d30762d783129837037c2d7c5af0c99306618a8c1785c63056601864a98270c6c18982c918231924607c6af0c6130362d1859f076614d2605c45108860ed41a382ec910716942d084a70952220a41ec83d094620ea2d9c4570cee16d42d98000981318ec603c5ab0b5316a40004c0588ae0b8c3388c038d6218ea600ca3d07ca2ab22d7c5af17ff19cc22b4bfd929212d44a14bfb8a6a07e41de4bf9894e12a44b54bf78d3e19ca5fac6b10be92fce2d2859f02ce131a5f8c33306292fbe06f810297db11fc29b435386a605f424484d697d7114422782e5060d) (ReplayFast.packedGroup 6 0x151c2ee885f0fae06d44d38a0d0b42168c28a82b90566113c04880030a36199c322859f0b4a25dc20180cf12ea16542218893057a119c1c78a07118a0b2c487830500221f441aa843b05f60e7c16d83bb12c523162cf85a5002a0b5401180130fa1224e092865b08d20b7616e801490bf085c06783c900ae0212425c5a30b3e11fc0fb84f10a6d17fe34b85fe903b168c2cf8c6a902b168c2d0838f09d21442405c62d0535201611b88ee8fc7118c24c47d58b4a167c23c84c68f9716e4301814e8c4b0fa44b645c18b82189230ec6bf0c391a4e15c82b3089e023233acc650149196e228844b064916c655083331569029e12d80a6860b16942cf8305090a16c2182c5a50b3e0c1448745e98d7e17a2318c5a50b42167c40284a31005185611b8c2a8b9f03740708a4e833b03842d185a10b3e139429a85370a260e740eb81b506da306c0ce45bd88d2144a16ec4a1058108062d1859f05660a94100820309ca11f41dc8534858316942d0859f05820b744bb45b1891620ca2d3c46901f10c2e18d8a9a860b121c40a42e1877a14d216ec4a710bd0b062d2859f0581002e2d285a3093e167c4ba87d71066243c245800b132d076654681d914f50b0625184a910b9073e15982ad039d067e2d285a308ea04cc24d4015802a16942cf892f0b4224d415682b702aa0b020ccc4eb08bd056e60482dc824b168c2d0844f0896144c28a84e90725005607185a30b3e24cc2d089350b4a24bc228844f08960ae415b82b3055a04942418485090e23fc40e80150f96056c069819901d6224c12a80b10fc6067c185813d012212043ea8bf300ae1344505419f842e000c00b87d50792015c04481c118be17720ccc59f0b4a24bc2d082c11269056e2cf85a3126616944978125090e20742d0893509fa0b84449401588a20ae415b801500a904960cc815b033e09e42cf85a31266168449a85a508a2113c22582b9056e0acc40e849f024a13ec490839b060a015404887cb0faa00144c7819b0ade267a249c1db03362b1a092c19f0b4a11942d1849b08de167c499881d0436127c13c80e30249056e0cf82790b3e119407185a31266169427c8199103a127c24d846f043604962cf85a1126a0ab422582b901621f8c12d80cf089e0acc24987cb024a000c46241258b4a167c497835702fa165415b82a5024a17f42dd85cf0c5a1a4c024829b09ae056c0b5880a892716942cf892f02fa168c499859508a20ae415b80550006004c09287d50bfe0f242de86ab0a8d06662cf81991126168449a85a5125e0b8607582c1894a212a13cc4650b4a168c23a812d093506662d1859f0b4206d40cf84650f021694497845105720adc15982a505c23094289845d09ca13a424d8499026e04b402a82030f9622ac069817f08ae0bbc0da85a10b4614541bf859f0b4a24bc49a84a510960954499844f088619bc33a85a70b6218c432d82c10926066446a8141101609e4492836d07760bf4549449386fe2a3464d8a8285c3167c2d089350b4624cc10b825509fa06d40cf846501c61e042ca8615037e186c2dc86a50a8e0f1c47f845701f2124c1704615833e168c2cf89330b4224d427e87810c2a0b8422b4615832e0acc152847508e229e456182030b57076c45542e18ce216ac31d85f50cde169c31885a30b3e24cc2d0893509fa25ec12a819f08ca1e042d2892f08a20ae415b849b0932045409b812d05de015453c87cb01fe04040bf82c504f22a6417082fd1549067e2d1859f1266168449a85a5125e1294425819f08d203c455b84fd1125067e2cf85a1126a1e042d18933033e2adc27e856f09f62aec61684f309ea13b45558a851572316430a865b033a326e290836c985b16842cf85650466091422b8c2d1509067e2cf85a1126a1e042d18c25150a326c2898511036a0dfc0cf8aab071e2a5464682c8993b19bc22b419f8b42167c22b86750b62185432d819f06de08cc2ab85651575326e2cf85a10b46113c22582b905660ab42748c9b1126145464e80b1141203e416a87e300ae1f5400b8090993b113c2258392993713a4555859f1412141c64b892107062a525fbc45717ee0c42462c0051189232e2f386b90bb91a562de8694918b02443ea464785660ab40ea44a1856e0ab40aa449f8942116424f45198d2e191a28ac51908b61452455c59f0b4a23142d088cb094622ac64cc45108960ca2624c2d71892119c55b4c9788ce0b6264ac4e908bd324e3528c918d721ada2f8c5f10c6f198c31b4c8f858a323622b863119171abc3374c89855a0a940cd8246990f2aa41998ac0984b11a42758c24989f313c1b84c8588ee1312641c47905d93206625810298ff0ed41764c7d837603a263dc40b015d31e614380c88d4f0624075813884f30f0c2cd821104f2148414d85450d4e18b235ec2a508860322056c0d70159161621d85850d7a1992271cc6f07e10d962d2836509c526f64de89bf057531de2218445057531d62d284e298e718ac14d4c7189a212ea637c37706f213cc1fa4c6d88ea044a635c4e50a6d14e629c845d0a7531a627881b098cf041410046a78b761a9a632c43b0bce1ae43334c638d72180a62ec27318b919ae06b8415015d16fe2df866b08751af635f86bc98c3177c2eac6b10ba92ed61f28bb498bb092c1058199053631740de4c5f8d72186a62ec61b0d72)) (q (ReplayFast.packedGroup 6 0x5422582ad057202bc00585a10b3e128c02286310fd6024c47a4041846e30f2009ca731572076c542400b8b4a167c22582b9055a002c05887e88017167c2d2845105720adc15982ad054a002c030801300aa310c3e887d719320054011897f0106269a009c4510896004c19480148027167c2d280030082256c0098045863e26ba009c00b00c216942cf844f08860ae415982a5018e200c049809511de004c4b64041801601842d0859f0b4a25dc12d84030b4625d42ca844f0896110c15c82b3054a13ec1e28045018e200c04a896d07ea0fc42a8836b0ae21aec2dd86610712016402040458b3e168c2d289750b4225dc005806104b6100c22782b9056601041e280cf043a016404488cb0145004e0098041811a1f5a009c59f0b4a0a94221800b00c20ae406388030b4225dc2d189750b2a113c22583c9043a0194031896311560dcc1df83f30a3614cc296855108be004c27c84fd0722228423581a3039d004e12d84030ae2324c2a1400b99320b74228844b065201042dc800b008a004c00a85a50b3e16844bb85a312ea113c22582b3055a021c27c84fd11420e540e984f7014a15bc16089cf028a1592052c5a50b3e114415c82b70149021e02085b9002a1adc2f385a10b3e16944bb825b0806165422882b9056e15c404380a580460e3a043c5510b42167c2d2897704b6100c06782ad054a02944e58c25048e20144dd4013802a16842cf85a512ee168c4ba895b09f60f140438013014f11ac16c40878cbe179c20180cf014e0c841c540138b4a167c15b82b3055a0a9402c87d700261f440118085863626f2038c46b05ad011607180410b721adc30d85a10b3e16944bb825b0806168c4ba8595008a021403888a109fa085c2b881bf032e15442d0859f0b4a25dc2258443055a0a9412388ef0aae0fd44b640858b4a167c2d18975060a127c4e380a1147501c607180410b72180c2cf85a501d621742d0859f0b4a25dc12d845105720adc02887d1004205dc0a740458016114415b82b90b3e16942d089770806033c02085b90bce029c2d1897504b6186c071804511420e3c2d2859f007a0084021885c808b13f410b81c0808703ac00e400b8b4a167c02085b9008a256c22882b7057201543e885e7089e0acc03880910fae015c450800b00860c34165801500460b044bf80eb000a20ca005c59f0b4a0ae4159844f01221f5c02b88a108a20adc02a87d1121e002c04280eb00422172038c59f0b4a114415b82b900aa1f442d089770806033c22580a70046005419682cb121e167c2d28451056e0ae402a87d1089e0acc0488987000e1f5a022c59f0b4a114415b82b900aa1f4432f85e70b4225dc20180cf0b4625d422584fb078a01c4053838b00460af402240718b4a167c22782b90566016403840858b3e169422882b7057201543e8844f056625fc003807181221f5a021c2790b3e169422882b7057201543e880410b72179c2d0897704b6100c067844b0886010c1658015004602944db819b139e0fd4312404384f2167c2d28451056e0ae402a87d1089e112c18480430046011619680148087113c22582b9056626ac048839307360ed4612820100f501062d0859f0b4a25dc06785a312ea1654228844f08960ae415b85dd0d4a010445080430fae0f2410e8087010a000c02c805512b61f4400280071066243c03880eb10ba02ec1868045073502ee16584a9002901c62ca82b705660ab40ea813f008b13e424185468087113c15c82b3011a1a942cf85a30b4a25d42ca845105720adc0228963078601c43e88055017a00440098833093e086c4e38a090a8a028402140718b3e168c2d28975008a258c05d821b00e220ca05dc59f0b4a01144b1862b019e16842cf85a512ee096c2ca839f0536199c03882b90566113c048803d003a167c2d185a512ea0f0c2d089770806033c2ca8451088602ec401841f08760d441a78015129e196c17f8342817716942cf8443057201bc455827318f223ba038c2b90566113c048859f0b4616944ba83c30cce16844bb8403019e165400b890f06aa10ec20f86bd100501162cf85a50c5616844bb825b019e168c4ba859500e201cc40188ab042209ec14d859f0b4a114415c82b7073e0e3a020c62b0bd617742d0859f0b4a25dc12d80cf0b4625d42ca845105720adc10b885f0fae02ec21c83c3078e258c487869300e201cc40188ab04f60a6c02887d1008a16942cf844f05660a640bd80411066030400b880300e228d2022c59f0b4a168c4ba80bb078e243c1e189630872177442f87d7042e18ac2f585a112ee096c0678595135601c40398803115609ec14d80c102f60114419801712fd02ee2cf85a50b4625d42ee885f0fae085c2d0897709fa1a942e680cf0b2a113c15c82b30a8e0bec02d809112b6000c05d80bd0fa219141cf804a8c8b16942cf835106aa005448782cb0cb50e7e2d2859f02ee05c442e8143110902f60088013060902ee15c82b30b3e16942d189750bba217c3eb844f05f6023410b85a112ee13f42ca86a50a8618ac2f5825b019e114415b80a10086258c0388073100622ac13d80bb053601041c740438cce17ac2d0859f0b4a25dc20180cf0b4625d42ca845105720adc29088ab00de200c20f843b017a010c1c7c0510fa10bee2cf85a30b4a25d410b85a112ee13f42ca86a50a86) (ReplayFast.packedGroup 6 0x2132410caa115720e84555481581c22a12409c337066a2a8a408c44b08860fcc3f5480d812201e2403ca6f074229c2402c3a11565077e53e81df144d200e221845106922b0455187ff10030cd43f547ff95460e8455647fd8d6218ec16f47fb81d217be22b8c8b0bdd1fe61f183e914711fde2d1859f001625c4243882c8f8b1f144fc461b8c36180c2d088ab0c36155446047f58b4a1684005896b0aaa23923f8c5a50b42002c2a9894c88730c1451b8aa91546168c228844b08860fd41a083e90c3212cc21c890089770b8c25d868b0c791ace27d88248ce715bc22b855b0d6619ca3f7ca77155a30043eb46438c862fba3f5c5a10b3e24fc4a085531271196e2d0859f0cb6180c471855311c11fa655683a314451a2e34f868a8fcf0f9449c47e583aa06ba3f1c6af0bde03923e6c5a50b3e2afc558833307c61f323f0cc87158e2acc521865d87ca19723efc4a300291726225844307ea16942d0852d0b92100a3eeca3b0fb30fa418a47cd97fa21d232dc5a10b3e196c46f461595022aa430a8a368f93038461546198b4a168c4858969091620a230bc6170c3116ae15282b304062a8c5548aa714de16ac54046bb8d761f3455346bb8f921aea3ebc0df189d1f4625a894a8d1316942cf868910e51f3e456851f12791f3654f83a5143d1f261d083a914411ee60fa807e83bb147c61e41d98f72286c0ec81dd14d51f1e18285a50b4618942aa880711d6122c46646258b4a168c2d086248d772ac41d18a24860b168c2cf800b060a1aec24489128f8b0a94159820313e627944fb89e90b5715f42d547c38b46167c0058967090e209a3e0cc2b15191efe28f8c2a8f770e7460247b983b2076c0ef8a1c8f6f312c08047b59042208c24288128d77168c2cf8305106d1ade2be84bc86cf168c2cf83668d4b16942d1887910ee121443346938886113c1e085a50b3e2b045638aa9190e289c1d48689928212d449d436786ce1a2428f851d10c11a262cf85a306ce22ac290887e8cf31ac4344466194e2076c541465f95862ac40518a9a8cb7257c2aa89608c8b076c64046318cf2115a315c39d05c518964b988310916243230dc5a11156228c2a988a48c07156402a45eb8bce25242aa89468bcf16842cf88d911ba154c46d45dd8b420054469855311a1173641d84b31071011602283e90b75172618f89c88b770c7c4e745b9897212dc005452d947a0fa4560408988a2110c0448841068d02262cf845d0b4214b42b281470b4a132c0cd81450b721144225832905721af415b80510b7617242e689c9011220f419b84b50f9d173615b82b908a2014435e859f08ba16842968565028e112c0a28329033616e42dd831f0b931f043e380350f7116ee2cf845d0b4214b42b281470b4a132c0cd81450b721144225832905721af42e689c90b760cdc2e4883c8b9b167c22e85a10a5a15940a385a50996066c0a285b908a2112c22c83290ac60f7c12282b90d7a0ab4057803f0b9a03dc2ee83370a8e00bc43480230fb9177653b812b133117362e78a008b9300bc2a345bb866e0e7a2dcc45108960ca422189a313ca11ec240831f068e27cc4f78333073d14b615c86bd056e114402885a50b3e112c22183f50a5a11ec23c83430996050c0a383290b5a16e422582ad057202bc2e685bb0b920fa43df87c9004e1eda2dcc52d0b4a167c228844308f20d0c26581430b5a112c194814708f60fd415c86bd0b71174606f88528b73112c15682b9015e16e42e6c9af139e26dc4e083e901be22e22dcc5bb0b920fa42dc884f0fca009c48b45c995520cd418f89170fc202543fb45bb948628dc19a831f002a245c2ac88ce8b7300c418f87f88b5b1144225832908860fd42d285a11346275c4fc83e9063e100a296c44b08860fd415c86bd056e114402882a50a5a16b419b8335147a2b0455183e9090205ac2dc87bb006a1f0a2dcc03100661fc22d6c59f056e0a944f989d713f20ccc1f489ef090211f40b589f70afa002c25b88808a5b110c228834708960fd415c86bd055a02bc15b80510b42167c2968a3d139227cc56083e9128e1f944a487cd0ff61554010802f11b2213c0a088748a5b112c22183f505721af415680af056e1144028852d13f2290c2dc8143028a151c2d687c501261ed22dcc9cf08a2112c194831f073d16b62a3802f0fba025443a45478b4a167c3ff87fd096a1fba296c47100aa135e2d085590aa6203446d814710f511c62d285a10b3e250c4a38949096a155443a814711b110e62428944880724a449384a510890e7e00a85a50b420e4e48c84b31086129448e4001816a00ec00085ad0b910e3e0c58050871712ec1888c210d1d0e26214859286cf218c443887c86a30da40c98052865b09bc2bb430986b20d0a17dc59d09ad0b761b3805085b3143c207857485a7168411585090a950b2e278837c858310f42208328853313b42b2425b86520b4a0e9c5a50b4611cc17e87e2838311f40e041cf819201da05ec4ef017907062778c0c832f19b42e840e382fe0d5c02340bd8b46167c2388534817713a461940b189ca1184238845e814b0bfc16a40a388ce2052032c0650fce1f7c04c87d880cb01943fa809511d1015602a845108960ca4044c2c10029015615c86bd028a0152043c00b0b46167c47984871021019604b809310010156228844b0652))) (q (q (ReplayFast.packedGroup 6 0x167c22782b3054a29dc53d8a7d066621341018a6b01c217ac1dd84f30c83158c30ac3df184517ae42185a30b3e1f3a11bc5a30b3e002c4a98485120d03f611b855110be11442258443068203f419983f50b5503f607e87c686cf038460240fd808203f411b845110be110c1a085eb0aa2113c22584f706cd17ae2d1859f08a2113c5398a7b0afa0ccc00589530a82121453c890701460c1a11bc5eb10be2a240708abf0aa2168c2cf844b08860ab415283f5048e28f4296823711d21efc47345f78fd617d617183df060917ae07e84f710be010453b8551089e112c22183678bce06cc0fa83c106cd179e27b8089089e112c22183f506fa0f040fa8103828e044a07ec10301fa209a2d8c2470bcd0c1660a831483bb112c221855107de113c1dd88070609040e07e844f08860eec42f8a89157e20a40708aad0aa2168c2cf844b08860fbc32d83e3046625740ee896081fb03f408183f3889e110c1dd885f057211441a083f30d7607d435e807e87e7112c221855107de0c1619987ea8207113c22183bb00820adc1598a7314f6201c2be81030f86150409d8c2514f103f622784430776217c07e8abe820715442d185a10b3e112c221896512ce154c1f9895c81fb217c2a8844b08860fbc032c80313e5010602085eb01fa022406f80650082066c2d1845b0b3e14dc0eb8535073a217c5608c07020503f602080fd10be0acc15283050406066c249cac7092622ac56085a50b46114422183411162321c41c443983361f82182c3050082213442f80df190e1eec032884d0886116c225836787ea0df2182c041109a217c3f0410381be18ec2fa82e30b72040a0d4cbf517dd01062a8806508b6037c04485a30b3e01040d4853703ae18542d1806508b602242cf8041035214dc29a80fd089e110c0fc83bd06ce0c146344367889e019422d85a30b3e022402081a90a6a110c29b81f9077a217c550855101fa037c22582b7056608cc1fa8a3706f60fa44298439027630943398aa48353217c2a881a880831544032845b01fa037c42f80890b46167c1b385370a6a075c1ce85b10c9a32242f38aad151214b40208a3c8b63113c032845b0b46167c04483670a6a110c29b81f9077a0e740eb885f08a20d042a880df08960fd41bd88530bee204c4f985b919010d9e2a8885f0896110c32083f519120d9a182c85d08a2217c22183410aa2019422d844b07ea16ac1bd88130b62214c18289f28c83114442f844306821544032845b08960fd43e6837b06fa214c1ce85f710260ccc4f945f788b603f406f82e30c76190435886630c9617dc3ee87b5022a217408081d7035d1f3607e844b0aa2110c1fa87f90f9a0ccc3f7c85f10521fba3e6c44f08860eec228885f068215444088829108220822f5c19b155101963e6845110be110c1a08065011203f42f5864d089620ec14c8ab307de2b0455d8a4307ca321c420c5a50b46167c4a489451286121c25a85d0853316842cf8298907717ac64447cd8f9a019404480fd0bd6193454f83e31542217c22584430aa20fbc41d88410fe920ee2f587c68f9b17ac032808901fa19343e688278f8e179e22584430aa20fbc228885f06820ccc2d5c5e70c0616aa3e6c0650bd6022407e864d10be2ab41f1844b088615441f7845106821f1c2d5881313e51f1e2a882ad054a091a2f5c065011221c2182c30509661f1a2d5c5a10b3e17aa1b3c45108860d0407e82a50566080c30d8013104e134400587f50afa311c3f840658f9a0194044845f09d203f442f819b0b560a94159820308a2110c1a08367151e2b1c55d8ac5190e076c2a08843106d0d9e42f80fd054a037c15b84570ce21ac431d816b10be03f415282b304063224225819b08860fd430d882708a20d042d587c506ce204c41d48279512076c55f47cd80ca022427b845e86cf112c0cd844307ea11441a08a4113ee204c0ac83e910e906a65518aa715422aa442080af8afa002a032c1a9015e03f4152885f056e066c03285aa815f022422f885f0b46167c2258443109a13ac1f98367109a06a442f80fd056e0a94032c16b0886112c1f9844f0776217c2cf82b908a20ab41a486bd0fc202bc3e6865b10520e842be8065147106a6644808908be217c2d1859f0896110c42684eb07e606a41b3caa3154e2a845548a37153e2a942be854107ce25c20d4c84d0112117c0d484eb10be03f415b82a502d6110c22583f3089e0eec42f85a308a20d043f087f90f9a0d9c41385b10b721ffc55e854112b9217e04485a50b3e114422183430989185e30b81a08c870224432845b0112168c2cf85370a6a075c1ce86428b97198c2e547fb81ba1fea42ec2b7056603bc09d485388a2113c1678306909f13c45fd8536909b16842cf8c569087168c2cf8843184e22aa421c51d0a4622ca420c4d1154520e641c86429077168c2cf8c2905c51ed62d287b51076122c2438902907716942d1894b0912241241cc51d116520de17185250c7e1a8634686a081d30374074483387e2158a416c5a50b4616842cf88d71276250449e893f103e121c2aa8aba8f9f1f3c4a048298ffe2afa413c44308960fcc22783bb0b4a168c2cf8157104e20143fc89451286252428e84b5157d209e344881115811ed62d285a30f6920165548805158d201e4038a7a8927124c54748238b4a168449d893f094a) (ReplayFast.packedGroup 6 0xdea032c5a10b3e112c221806500fa13b4419407d80ca01f442f8aa7109a2a042278443077611441a085df13dd01f6221844b07e2217c07e8065109a196c199845108860d0402082790b9e113c1dd80890b4a168c2d0859f05720a942b385630466116c06486bb0936067c03e81d7020a1a240ac8c2b150505662e783a10f8101f615c844f0566024403e40fd80ca03f40cd8a6e81fb01942a8885f08721932032c06513de2a7c07e85e715020384554885f0082168c2d084510896110c1a083ef07c6204c2d58945128e08cc62a80b1154903f614c806580ca03f42f3804104f2173c42f80890b46167c0ac81ff0a760e740ad8ac103430ccc602415b8112168c02085a500ca167c07e815903fe14dc22d849905de09e429d839d103a112c22183ef08a2217c1a485e70b9e0684199815a83430ab415981d115122ab44f98abd14ae0f8c19a81b711290566225844307de114442f80650692179c02080890b4a168c2cf844f05660a941de85350a72116c24c849b05de319c0ac8ac11566289c19983a30d1105662d1859f089e110c1de853908a20d242f3815906661a242d582df046618ec358861303422a0c1d18a1c82b327cc3f4880081fb0194020885f01fa2b0453e89f90666056207ec85f054a01942f38041055a16c407e415982b2190a0d0c0e103ae068207eca77155a037c1f180fd073a313a07ec0df011216942d1859f0a6a14e422d81d7093604543db406581fa077402082790b9e217c032833306ce2014602436790be0194199844b08860fbc228834905c30ab41528237848e16aa0eec0fd10be01941f9869280cb112c22183ef089e0eec0328abe81fb217c15282b702d6110c2288349089e0eec07e8ac1100a0ccc34440fd81fa1fba081c49314f903f6221845110be0d040ee80df08ae19dc33186510ff22fc2020c0fd05c208dc2cf85a109e621345408565046603840208a6f1856075c081423790be03f455482e1008229bc04485a30b3e27bc11b884b09de2a0429b81d70c2d08de07e89ef0886114442f834915462aa41708aa70afa204c55085a30b3e11442278953046e150418380a315490b8602080fd14de02242d1859f089e110c2a3836709da0b8429b43678a8e03f44f7844308a2217c1a483671502113c55383bb0bbf03842d0859f102617ac22b81d70cee30ac33182330ca2159c1ef83148a8f03f44f7885f153e0d9c54080e11552115c33b86630ca2204c1f183148533217c5518aa913de110c2288349154e15f414c42e183fe0b821b3c0fd10be2a8c0208a6f08a2110c426884b15522a9c2be834913de0a665548a9f0b3e112c22183ef10260f8c4a440fd86ce03f42d1859f011213bc29a83b7073a217c2d085470532158c11983df0bbe0ccc60c45df944628f44f98813016a0b8c04f863b0d62177a2a3c08901fa0d9c27785a30b3e14d41ce85470d4a19c4542865713e119c61b380fd09de151c04486a50b46167c29a839d0886114442f834906660b8c31d86b10ce21af454780e108ad1af6171863b0d62192c18a84d10fe11a9607e808906ce151c27785a30b3e14dc0eb885f15822a244f9861781c2204c61585af0c060c522a3c36701fa168c2cf808909de14d41db804110be0ae42288443056e0a944258a7714360d240b589e501960ce42a380b514610d9e07e80410112168c2d0859f089e110c2f3836709da0a642b185370a6a08cc1ef81d7073a0ef40ff8a6b14e217d60708c3c86cf03f42f38089089e110c35285f50c2e0e741de81ff103a0d9c54789f90caf038419c8c0486cf110c228885f0692112c1f7833306ce16845418a8b07c615bc4a3461781fa1a942fa885f0b3e168c29c81ff088611441a485e708960fbc1998617046616ac5598a2707461f3434445f58d4a217c07e85e715822ab44f985f5073a204c1f186568beb2a2455680e11582168c2cf853903ae07fc2fa87e90c06313a352c85f01fa179c02082ad054a29dc2d88a7c8c2f075c3528ab3151e289c07083a30c2d1a960eb87c90b42167c5418a1d0746195c171863b0d6219c422b879d0aa61e7a2fac7c91511179e04485a30b3e113c221884e81fb03f4020885f011216842cf845108860d0432686bd0bce1efc19987cf09e6117c2b1856507be08cc3e186a5073a17d2081c08902051a9622584430bd6075c63788530d4a1f2454246a58bd616942d187b5046e041434486a50a3a1f423e7cac715762a3c07085af062a0f7c3e787bb06f91f3e2d285a309d22b142a084d112951f0e54680e118451efe35e85e706661efc5468ab11482038445b47bf81fa114442f84430682010432686bd0bce0ccc3df859f0b42112c1f885670466113c1dd85eb03ae1f0c1d087c915051f0e344814110451aee221844b07e2113c1dd82b3054a081435d85eb12722ac41f28a408f7f113c22183bb0b4a168c5638abb100a17ac49e86891276121c082881e8d2711442218341190e1efa2f3c04101fa1934228885f08860d04227884d158e1f0c64384f70bce06cc0fa83c1144e1a4c1d488730f9b041441647c381fa213435e845110be110c1a083330f7f110c22583f1089e0eec55988050fce290a35ec0fd10be16842cf8ac1109a2a24070865b09e6158c1ef8673917227ca32dc85f157e1ffc55689f31026300432b464d88a2217c22183410b42)) (q (ReplayFast.packedGroup 6 0x155440447ef8b4616844b7855511cd00065138a43000227e23f5c9c90afa27322f5c5eb08ad1fa6227844b06e60e423f3cc2106250676288837f03391f961f18c4e8fc729ac0708bf68fc3037c5fb47dd81121f562288443068e0ba23e9c4510896096a3e8caab07022ada3e7c63705891f36508857d141d1f1655d857d1571176e2aa85da8f870c443fe864a8b9b16942cf85cc8f8304ac08747bf896621b23ddc089023204540878a768b9b1eec2e6883e8f7716e42d2859f10a212d442a47b788a2110c065834689c700542a9831287af08941a043d1888e10fc1eb83d109c51ed620283f48d7f061c1dd46bd8522032235dc017045a024235cc4d10d6319bc25646af93d627b422a46a98a82123a353c571192231ca24ec465026e0c0c24e80f705d2063433646a584ca060415d469f88f20ba234dc56b0aca10242f84699938a270c15d469789ce143c2b442f395a60bcc5df46938a821412346c31f0d130c6c580468587022d5233ec31f06362bea31dc4f5038e18ea33dc18d077519ce23a86728cef0d741744673825a043a2d3c5b5062507360e685a6893b119409b8303093919c620785f184d20d2a19ec22505c10c0619e830105d10bce17985e4892f11ec08784970991039616285f101c919be3418c9c8cab13cc1be460f981e0b121b6c36d0cb219542da8c0f0622183c161413188ea04c40f681108cdb0d741dd436f862a23dc1b7466989a21242333c4e708c2117a30ac3e50c290bf623982fd05d1199608b80e48cb711cc32d466386660b8a32dc2fd05d5195e64685e48ca715dc639465198220c42326c12b01e5190e19a8c17062118ee11f81b08c5f073409485a68c5b116c07d462b88d603ea314cba50bbe2c7a313c35d032231d2310c39d1881185e1f282e905d60cbc1ce8615862a23dc2f146138b6a0c52307c2ef0c130cbc174460589ea07d40d945fd8622304416245f788f2179a2f6c31b059117ae629836c8bcf139c44445e586360b122f1c3e506e1177e19a82e28bb7038462a40bb8aa202ea2e1c227187d15162cd85448b0f165c2c345838b2e160a2a1c59b0a85039606e80e481cf0374073404b81a6012a023c0d3008d15c62cc85708b6319b432945ab8cda17b22c9c6630bc9164633185da8b1f1a5c307458d8d2e18122bcc6a90c4115de35c86268aeb1a3434d45738d1a178a2a7c69f0d091536358867c8a971ac42e145478d5e1a6229dc6af0cf5115e33b8456887719a421d452d8cce10ea270c66508750a6e317829a89bf1694044859f098902fe06680be8093034c024410181be040207fc0df01fd030606680c08613109c18443898b3e0e2216cc5a105b10f662d183d8865b1684196438f81b60e3a16ec0db05b9038e06980e289bb037463e44db81ae31ea249c0d518f110e611386a688271684209404f81b6013a026c0db0099014e06d805280a3036c02840ab81ae02aa054c0d70151031e06a80c687e7169427043bb8b4a137a1b3c5a509b90d4e2d284da86a316741a9409181b20242046c0d901190d2e2d085788693168c2a743458b3e164a1a0c5a30a990b862d1854a818b035406240c981aa032215cc59f0b210a662cf858e846f167c2c641dd8b4215da0e7c5a10ae906862d08572833f036c1a8415b8faa01020acc0891039040e135866a819711ec5f940bd853618b4058c6a90bf9023e22b87e30cdd019e314829a80cb0d2c22083448083022415c845108860acc15682a510be0104032806709de02f41db808f109a02c422f8465018e0d040e880cb143e2a045528a3714a627bc05a81b710261fca065c065011e019c27780410112117c065884d017a11942e7839d0341032e228885f08860194047806709de0d04044884d0082117c225846306460ab405882b308ca074454489f314ae2a5c55e81b71026032a05dc44b08860ab415283f5046d023e0328067011213bc02080b108be118c227844b08860e6c03ec3f506f5019e0328041011216842cf8067109a13cc2b1845f07be119423185cf00fa2a4418d8c1c80fb019c426804101120194279845f08ca173c2cf85a10ac6217c1ef8673066616a4358863b0c56019427980410112117c2308463089e112c0ee406790be040c020807d04f2056c2e782b3054a019c102808f06661eec05d40cb8636223205dc0650082113c22580bb08b6118c23081dc8177010415c844f08860acc152819f01922032047c44308a2217c1a480410b42112c56089f31026023c231846106462a5c55e831b0ade2472047c85f008209e452b8a8900ca112c22182b3055a02ec0e88abd036e0fd4296889480cf110c020807d01120ae422782b3054a019c08881330122073a033c04100fa09e40ad85cf0886114442f834900ca0ae422782a50782032c14c83330bd62b1c51285f70c2a0ae422782b306fa056422d806700d2067c04787d28533110c2288349157e27cc40985ea82b7019427b844300fa0104044844f0896117c231846102b607d41e081dd87360de20adc0410112019427b845f08c201f413c82b3055a1f9203ec85f00fa040e5518aa9154e15f402a407d90be1144221834100fa1f14409810305c2112c1fa41598b4222ac45a8553115d040e15282b30406040a03ec44b08860fd4020808900ca13dc22f846308c2113c225807c81fb1afc304407d8736) (q (ReplayFast.packedGroup 6 0x13fc323889e866306ec2d285a108a2112c1918421002a0cc4259892c8843114422581bb066e113c2218420866306ec228844b06460cc419b832f0082022417482ef08a2112c19185a5089e110c24782c50d5d123e3bd8c8c88430c6c35743ff823a1acc417433189661f7a163c0dd0c6232742f98c0f01d21404163417588a2112c61d846508d211ac0dd845b0b4a168c2d0859f02ea2adc54a831b002a01041988ab90afa2aec2b183c5125a24ac2fa851d0fd2248a1e2c59f0b42116c2b183df09660c3c2da8bff109a2052198c45b0112167c2d18535073a11442258c3b08d6119454a8469089e07041c88aab0fa21ddc2f5417582ea0acc15b82a5063611ac156831f137905d6268800b08a2112c61d846508d211ac22d80890b4a168c2cf8595089e17b449588170ef6086c24588f9060e123c4bd8515123e0f141ff81751586150c29a86ad17d6246421083310b7d05d610d857d0b021ae412c81750d4d145654c837f191a0b0a247c5a50ef6168c495844f089615042fa84fb072232740e08c0f05862a6a0ddc45b0b42167c228844b0c122ad40dd8abf0a2a11ac2348c3b152e2af418d85ed0ade123c56045f58b4a168c49584fb123d17b62d285a30b4224b440d84871261145652b81bb157e145456080dd0b4602242cf845b0a6a0e7402087e509cd14562cf845b0b42123e34e85628377182455a845b0b4a168c2d0859f0a2a11ac2338a57157a03742a08c9d0a7617b40dd84a90ade128c560885b091e15940a087ba837714543048ab508d6295c06e8c9d0a8e119c55e86930376282a2f6c609156a14542358a5701ba2ffc2da8467157a15042d185a10bda0b342fa8ac10ade189448845f588b616842cf856307be0c4a2f6c609156a14542338abd0a8211ac52b845b0b4a168c2d0859f12622064495856f0bea1eea28ac609156a16942d185a108a2112c54b8323063614542348abd0a821df44988819125632742528489181e211c16180f10a02224228aca970636114422583230c122ad42d285a30b42295c23680dd193a30dc60785ed058a0dfc3128515036a1fec07384a5091624aa304c463152e16942d1849f05de1194301ca5706360b1431b80dd08ad17d62528ac10c06211a2c3c45b0112167c2d18535073a2a2c42587d714f1160e5558461155d14b6425852c8ae31f5c539846114f114b622d80890b3e168c29a839d06e21964626854f095e168c044859f08b614dc0eb8535073a15bc2aa85f5151611a42e78c2e8a0f02d404f8c6100d9139e55f81c11559107619a87c287fb16942d087730ee2128c3b642d78082077e1fe82d709ce0704563829701120acc15287d50a0e31fc10381df0839141e16b83fd0faa29f406f85bb065e2fda273c2ef01121824177808905d60b5c1fe85bb0622193c6268ab3073a178c52143fd87fa0dcc17780cb0112066c518861714e110762d285a30b42114422588c71186128c19488a687fb0bbc3ee437585660a940e083b504090a5e3f1837507be121400583fd05ae0a5c3f1804106ea120c17782b7056629f406f8457184210743f8813d065e0c4418b80a50cbd107606f8c9d0d06121407b814b008a12b21fec0890b42167c22f8567109a139c27682330fa6066c53d429786ea1f8c24182b7056604ec31283fd00821214005841d05ae114422582970a0e0ca405245078fc6120c15b82b30276122c24285a508a2112c1918507102d0a5e312848500160f1c24582ef011216942ca845108860adc02987bd01a60d5429685bf19221b0c17483470962161c2c182970a8215c23eac2ef0fa91f8e17780410fab02243db82e88fa7150428f87c91515007e095801e86eb0bbc1ba831705aa141e16b85070cbf0c6c54e450781120c6c22f84e709da2a642a0830a86eb12142d2845108963074194877a86e70224279845e85af0bbc2d284510896110c2a8850700161f542a9856f0fc61f4c24582d706460fd449342d78b4a0b5c1b987a118390dce15e85510896110c1f780a30896154422183ef06d6002c04485a30b3e0dd41b985350cbe15f426f8abc8fc71f5425483170ade141c00585530aa20bbc04485a50896110c15682a505aa0fd43fa8857048e05040ad845f09e213ac185857d15791f5628385510b4a168422584430faa1f8a33ac0cf04ae009c33a47e387de1fe44b547d58b42168c2d2850712e61eac17780890fe6117c2748c9d0d0612ac18b82d50616150418d8a988fa716942d1844b08860fd44b4450785de1224283856f0946010404484df0fa919be3ee804089bf02240ad80cb02ae137c22f832f0fee13ac2e887e28a0f1214244855105de120c04485a30b4211442258443056e0acc3d786250cde052c26884a712620c8c3e9837f0ffa0fbc4b783e3185e2ab42ba8503155e032c22f813b0a0e03ea3fec37f08a2112c2d085a312620c8c3d780a3193a151c2818abd02b6032c0ab87f78ba229e23f9c1c1008119be2d185a10f5e1fcc33784ae8fe70c5c18d831f05aa26fa312c2ef0b4616843128489090a20d23f8c08905d11fbe09580f68bdf06ec07344dd8bde1374504469d8082070434e45db8b4616842cf88991136176c44e43738896110c1b983ee8c0705042b240878fde021c30187f68fdf16942d185a10fde180c2a988ed11e2121c40747ef8b421fd43f784871056) (ReplayFast.packedGroup 6 0x29ec06f8bf70ba20c5c185811b014a267208cc0550b4616842a088c71222148c08bc2e512c9004e0208085038200040448ab900aa15f455a80cb02b629cc0ab845f01be13dc2d48013035103a600080890b461684272819c810b112c2a8844307de114419487f901d2114422583290b4a1684042800b063e045c62887a509461e8208bc37f192e272c1c289a681d30adc15982ad054a1a6418f8084810f0c6c54940458b42005449485550bb90006022844b0b3e168422d856308860fc40cd856504660f7c2d280890002131c0ab84c5065e0acc15280cb109a1a7451889e50192080c45f88bb143502163bc8c1c808b0114225844307ea1144194808701d2021405d40e9808a0462042c45108960ca402280150b3e02242d28001098a0cbc2d085530109021e074846508d211ac022844b08860fd422883290b4a167c0448001098e03b40a08119010e045a08cc0010196167c04485a5098a0cbc3f08a7c81d30114225844307ea0ab4056845106520adc15982a502aa02ec0748a5f1486273c0a687db019202543f640e9855a0adc0aa80150b420fa42a98a2d109205344d740bb8b4a168420140458b3e02242d28001098a0cbc022800b062a11ac18f82a5055a0acc15b89b101ba16ba042c77f17ed002e15b82b3055a0a9418f8084800302ec33782c700160004076849508d61724225844307ea03bc234811901d2045e2d08ab7152a28ec2b7831b07d224a2074c5a501d22a6451f84d106360fa449340e9822e134418d80e882332b142dd8117157502ee005866f092a0004227845108d60c34095830708b602242d0859f0896110c2b18565109a1a741198c8907e2302c53581d90f91000633782c708a2112c22184a100aa0d1c000884d07ea17242d683370176135c23840bb8b4a16842dd839280030104044811908a2110c337800b092a0adc159813b09420d1c63f82ed058e116c2d0859f0b9e0dd40898157028e15942e485ad066e02ec00041198cde0acc00582b7092a04fc00b813b0232212c020808908a2113c22182a5068e032417683bf02eb07d403b41198cde0acc00582b7092a04fc02084a1002e04ec22d80890b4616842cf8451089e112c22182ad054a0d1c1f880c905da158c1238149020a14dc03b83be822f13442d285a30b4224b449584fd111d03a62d285a1056e0acc15682a5153a26f42b7831f1259002e2d285a3037605d408b84d10016129c074849f14aa037418d8119152903a608b800b094e06ec02a84d1059e01040ba831b01d2295454a80dd0233119c26e8ab681d30c6c23184610606294454c899301ba0c6c31885010be62a7407486650afa06dc5368a9b109629fa005c00b059e16842288443057a0464163c45108960b3419142bd80160b3c2d185a108a2110c15e834712a10af62d285a3093e002c0dd811709a205d42d0845108960af447e832305a2119c62489090c8e13fc44542bd8376045c268817514aa03744bc800b00aa134c167804105b616541e382bd0a322ffc1e285b515760c3c2bf83e108750af62d084510896110c17c82bd064604661a3891c822f114422185a10b4a002c16783471299002e167804102ea06ec22d85a50b461144225811906460cc4236849f06060b1c00583ff084224ac40b891905ca248c28e8a5b133a045c3db8a7a88430c6c1858a510afa0374280865e87ff02242d285a30b3e113c225853503820b941c8894b123224dc18d84fb15310b1e177845108960c8c22d80890b4616842cf844f0946005425a82c70a6a0704172839110d20e7c3ba891b122a050427d856508422b12163c4a5094611442258323002a123c1ff8ac5153a0b1c53143ff88b616842cf856307be0c3c2da884d0b9e2ffa198c4510896046419181bb08c20cc426884a3002a0ffc1e287c487ff06ec19884d108c21294251845108960464191801509f2010422d80890b4616842cf853503821a741ce85830ac62aec2a9852d0ae10cc61ff859f0b42116c2b183df08a2112c08c8323059e05d4198831b14a2037428043318b4a1dec19843ff80161184228844b02320c8c167804102ea06ec2d285a307fe1f14245848f8afa154c52d830b01ba0cc21ffc00b08c2114422583230b4a110c0e083ef07fe2a5455d831b0aa6249a1ffc44b088607041f7845b0112167c2d185350016114419185a507fe154c245ca9d0cbe24ac40b848f09160b121ffc5a512860b9430c411987fe002c23382cf008205d40dd811914b203742108ac50a03167c2d0845b0c81108622d80890b46167c2be85530aaa2b0c29a853703820e740eb8aaf187a161a08cc1bb02ea0104167846308ce0ffc210856f0a02298c06e8bff193a1a2c29d8c7102ae02242d285a3089e112c0878a7d023220bc35484fb158e20940e083948a03167c2d0845b0ac60f7c42685cf184510862d282b3055a295455b856f1576213454281d1033606dc53987b7112d0ffe2338463059e05d40dd845b0b42167c26884a314aa2adc06e856f1576158c1ef83318b5e0c3a167c1bb066e0cc423182cf09a227c2167c4210662119c23181bb066e0cbc02081750b4a168c4ef89f113ea1fc416782ff07fe260a210c33108ce118c0dd832f008205d404485a50b420154259883105d20b3416782ff125a256418f8421136604744bf44218b42168c2d28973156e))))) (q (q (q (ReplayFast.packedGroup 6 0x28e1ee808c811f0ee417640898862124a043c6ed0dd60afc3774085880e10341bd407d917a175401d862100d901560f781108003000435240458002170a020c00108a9005600082ba80171504057400188a2112c194800b002a16ec00a800b00822a7402a8045000229f406f8c8e8003015402280150016010454e807d157609e4043800080fb015402280150016010454e85a5010a0b14607807d001600545318055008a010454e8115010e0392042c48300aa011400a800b00822a74228844f010a04ac18685e507fa3232042c015001601540228041153a1694307807c800300540058001011216942d1849b04f204540728a6280ab005405d85a30efa0104005801505de323c54e4041802a002c02080010b460adc15981d3014a2aec4cf8055010a29f409e811b1031021600a800b0082074c55d85a50b460154065892a80ab0054005804100aa000416a82ef03a62aec05285a5056e0acc047814b01ee045409e80a30ef60212051c0410002029415b82b303a60154047814b01ee04f400a800b01fd021604280a2811f010400080a5056e0acc0e9808f027a1694080877b0d61040600a800b0082074c07fcabb01971344051c0cb1581023e00a800b0082074c55d85a500fa1a0c25684d1090e2b0439486310b6e0054005815b0196055c07f8a7c80fb01f4243877b193901f63948c9c80ab0054005804103a6000405285a50b420adc1598a63027e028c06e8817103612940474045802a002c00080890b4a168c177829709322aea00acc9900aa16942d0859f08a2112c221804507e2159c0a2814700fa056c6008347002a17341cf84a9094e2532074c42305061612073c4d1091a31c4345867e8177002c0208001011216942d1849911f6077c55d40af89a21ea2051cabb133e047453140878016273c0a68a62810b16a42a68668808b00041b940158b7220f42d285b90f7d004e1d286148017010400981d30016011404284510896010400981d3064601542be80010b4a02242d1849905de126c08a85510886021c00a83ef03822a6c53d82c50c6618d45fa85b501fe16e41874087808a0214228844b0082004c0e9832300aa12c42d285a1056e0a942a9892d096a05ac4374045810a010400981d300aa15f400085a50112168c24c82ef04f2011452d8a51109617942e78c8c80fb16942d080a3108a21642518856808b02bc0098279010a1144225804103a60c8c15982ad00fa005418d830b0382212c0438a7f01d22a640e881b70bb500562d28015017601144938141096a21aa057c0dd0082004c0e980010b4a02242d1849905de0f8c05781c10cae2a4a057c0dd0082004c0e980010b4a02242d1849905de0c2c6478a9a80fb0214228844b0082004c0e983230002169404485a309320bbc24d81150aa2110c1f781c106162a6c00a82c50f9a18e42f980e70bde06d403e8ac28147052c2d285a117f202ea042c5a30b4a0224000801309360adc24c804106060acc042813903a6028c0658a968147010400985a30b4a0224000849b056e126418182b3010a04e417780cb0c050216020801303a600042d280890b4612641778279010a04640518101022e15bc0578a78822f114422580410026074c191831b0002169404485a309320bbc2d0877f0cad04062d185a501120004009849b022a126402081d30b42167c54c8a6d0ade037c02a85a90ba22fd40ab81010996148c28f811681470214009827908a2112c02081d3064600042d280890b461264181849b0aa21684227844301462a6c54c81c10ade0fbc1c88a9307c624a44b5896f12ae129c27f88590872226a051c013090601040e980010b4a02242d1849909360454177845108960c8c042831b0146114422580410026074c19180010b4a02242d18499060615442d08443133a266c0e0856f07de26541f1892881470c6c2f286330c6a152c2da800f001a138c2d285a30b4224b4051893082332a5c53b80af81be195a051c21d07920d5c0bf854505f61a5435540858002022464a8041002609e4612820102b2114422581d3064615442d0844307de02141f1808715620054330855311510216020801304f23094100815908a2112c0e98323010a011430d831b061629b40ed8a7e810b30943e3407d80020492009c041010a0704000808900fa004c64a8ac2802701f40428013015e028c00080890196056c0ab845f09ee13a453c8a8b01be1912057c4d1015d028e08c807d010a004c00082d70b461684228844b157a028c274851106462a5c1bf831b0586005431a85530b4d046603e8041010a0704009800105ae16942d185a108860acc15280550afa04643d587730f5e147428f84870f3a1d7439883b505ca081c3c680cb020a27cc063874b006a1c9208cc041000202242d48bf502320c5c18d813b192a2a6209dc0010146029455e899b0196056c53c8157023603fa08cc4570c6e2ffc2a78001095e052c08c80a3157a032c26f8a79022a03dc60f411980020b5c228844b064617b408a84df058a2a5a03ec56f00aa010404281c1002616942d0811900fa13443d58bff0a9e12ac18f87ea80fb0104042801306d615442d185a10896110c27385410f5e30bc2ba86930a060dfc0dc8a8909ee01f208cc00105ae01040e080890b4a167c15982a50196056c0ab845f098a13dc19782030232) (ReplayFast.packedGroup 6 0x1c64264874306d2077a0dbc0dd01c2037c5ca812516c207fc5d681ed03f6008c0078ba5163e05545d5833900f201943c281b707422e9c32a838907a21e3c28e878b07ae0b8423a8666836f03740708bab175a2ebc11b81b683bf00bc36b417f8e16024c3b541258046003c092817e83b70de43da837c83a705840c8810e82ff038406e8ba5163e0cd406e80e1174a055438e83a9175a0e8c5d384ef01be2e5438c837906fa0194202842702ce0fd42c5813e824b03740708b1f016a2dda011c0dd01c2008c5bb40bd81ba037c0028219017a047a011c0e101ba2c7c0078ba5073a05fc171863d119204940ab803b004602d45b0412581ba03840078ba5073a05fc171863f0d42074c0eb80df172a0494216813f03ae0374070800f174a0e740bf82e30c7e1a840e98065024b038406e8b1f02aa037c5ca87190e861e3c01786d703b22eac09284b5175a1e2423f8369033e064c1f98133021d076623d84cc83a70e740eb80dd01c215ec2988527175905fe06e80e1001e2e9419a8b1e825f15840574023873a0374070800f174a075c06f8b9503fe2eb4011812f065e10b4171863f0d42149c2bd8065027f11ec263835d068504be07080dd01be2e545d2812508f613342bd85270d4617e4314412581c2037458f815517560ce417187430e3218fc01786a10dae149c25a878901d30da4073c19300a1008e06e80e101be2e540ff8bad03da07ec1ce800f174a2c7c0eb8a4d149203540ab816102ce041400a8bab04920ce417184bb106e18f4464868b007600e435b80b902fe2ebc12080650ec21cac11d821b0ca5003e07080dd163e008c007409d816a01b401d88c90bad013e298838880470e7407080dd01be2e5424081d700460cbc19b812517560bbc0b384c9099a043c24b84cf0af614c408a8ba9175a124429386a10d01008e06e80e116ee0e7406f8b950902075c30a8ba7076a0ecc5b08bad016a01b42eb8591119216d4351803b062a1f64293815707be2ebc2bd810f09e608842b582850409005e19b8314801f038406e80df172a120458f82ed001e10f4213833f086603740708bab01be2e5424082ed065e0bac1ad82ef02aa2934524801702ae1afc0118ba909a2039c39087a10f321eb41c5853f078614741fd8319175a03a429a83e309de2e9a011c0e101ba037c5ca848105da0cbc17582ef0cb6008c5d140378f421eb42ac8766802f038406e8bab01be2e5424082ed065e0bac1ad82ef02aa043c110801700462e8c32d8ba906a604fc268818f0e421d2401786de8047179418d8650802f038406e80df172a04cc09782ff175231d45d1832309a20c6c3bd400f809e0f7c07080dd01be2e5424082ed065e0bac1ad8b1f02aa0d1c5bb8af5062a059c325864f021e152c45e8573001e01e45b080b5006e027401f802315a21c5c17f84070649003e08a82ef01ba03840408017001e2b420dcc7250aaa1c9a0d4c0050de5067636684870dc1013e07080dd01be2e5424082ed05d60d6c1a38167021e088407080dd163e05545bb804f16c202d40ce871e809f03740708af516ee2c7c0aa81a9174e01e400b83e515a2013c01f86dc83530ddc03c83d3002e02420aac0e101ba037c5ca815500ea06e40d48ba503a3120417641b982aa038406e80df172a05d40dd4075851a01d421880c68353055414680c9037206a43b081d107be038406e8431086e1e143c78559175e15ac27984ed174e0e845d641d182aa038406e80df172a05d40dd81b902aa0a343c381c1885603220ddc28d086a01941a380c709020d6c03a82ea8373037407080df172a05d45d58337163d06b619b83150b8e00ea0aac1ad03521af4064829d054205540a441b78afa1e3a0d6c0dd01c2037c5ca817517562c7c21a8431085610dc19b878f0f0e1e143ab8523175a11fc29e84ed09de2ebc1f18ba68353037407080df172a05d45d58b1f092602245bb843508560cdc3c3819d87d20f945d78655174d05d60b3847b02ea047414680c882eb10d421b84cc82b7317c0df4159890613441b387670f5612b42ab87e70d0d04ee0c4825f0029036e26880d98e0a008439e40d781c204a459f845908d211940888b41167a0d9c0f7822509a22d0c2a087a881ab038406a80df14ce04ec0ad899101ae036c4dc8a0513ce067451940d581b205d406e80df01aa06b44e981a9036d035615880d501ae0aac15a82a301ba05640ad89ff1452276c4d880b501421bda06cc44501b6035406b845301b2037c50189e1145e26d405086c90dee00fc05a8031131a286437f801b00f20b941a141b7942a26240adc0db01b2056a0d6c9b502ea26a20d4c0db01ae037c01f86c9035205d44fd80a1142506a651780a114050676050803f0d91056606d80d902b227f44c589d5135a066e041803f0d8d056606b80d902b226844c089d10142020c373415981aa035c05a86f702b225f4050898482b3035406c80b50dd2056404189a482eb035406c817482b704ac00c415981b603540a6c0b5007e1b2a047c47d011d04f601086d48277038406e8a4a827313dc1bc412589020ba208ec16708f6044a08dc4310189046626384cd0c4e043a08bc4f5036104060e581ac81ff14ac19e40e5879e0d02065c26504be0a9c14e81b1040902ee139820b18e502be217828f0a620a62052c3dd04620242029c19300a5)) (q (ReplayFast.packedGroup 6 0x5345c94071800e01c4007408782ca005203ecb3f06662ce2038c12d08ca03dc0a1867280d71d9c3d685550f55017e2aa85590f4900a6014805b80b61d2425c878880b712d4259874280b310a42b0829880531e3c3d684b70e99006e3c7872700621b92008c79d0a421d72003c0110036055c07080df15f2001c197800f165a0cdc19a8bc7178205a423c8029007a00c401f8ad30d3e320c17782ff073a2efc18e82c50c6618d42da831300b22dac63f8bc307c60db45e583810bee2f2202cc5d5001e035403e806b03ae020401d8019026a0052014c0df01c2001c5968337178e0cd45e084790022006c19781470d3e320c5c283cd05ba1b4c02986cb013202d401486dd16d611242208c7f07e1014e21886bc8053035404c80930dba1b24212840b00810046003832f01c2037c0088bc7005205245968335178211e434f8c830992022402180530da200d4365405383260b72021c03300621c3a014c0e101be2be4007831f02a2052c0088bc7000e0cbc0148bc1066a2cb2014c0e101be11e434f84c905de133c1b284ad05fa1a1c3e78bbe8023038406f8011000d006e00380e101be058c5e38011866e2cb2006c3e506dd001e00380e101be003c57c80d9177e11ac18f83110c9217142e9800d0296017c07d400d863e038406f802d04f22d3a003c37f001a037c0708bbf15f20c742fe8071062219242a38683181e174c2e282ef001e091c3ba800717820bc41798bc5026e03dc0a5802b007a0072003c0e101be0bbc57c837f001e004400d800701c2037c007801b15a611cc57c80fb00520d7402980db0da900a60da873501c2037c3bd82030932129429f85090a0a2f22003c0e101be2b4c23982ef029600ac2568007099e021c0528498803711cc09b849d01ee0074180838e80230bbc00780e101be2f1417b8ad3169e010c39a80f701f606d400d803d002200a402c86ec80371b5400d802101020172021c14b005a00ac02d803d00861d3a038c0df01c22efc007846917920e1c5a7400d81c2037c0078071014e0bbc18b83110c961924601854b0b8a0b7c5e080df01c20bfc56982ef001e11ac57c800d0296036c015400d81c2037c57c8ad3001e03dc08a800d01b700fc59640d9863a1944164405f836a038406f8b4f00be2e1205dc0fb044e03da01dc0bb0076003c0a982aa8077037c07080d9007602ec0078153065e0aa414e80fb165a05ac5c28af904ce0cd45a78bc101421a7c64182dd0d9200c437b84310191036600780bb01b20aa4026800f02a602ec07d8269027e0474154825d06ce00ec1018267053a0b0407780c9040a036c0188721094a1c9206dc0e115ca2cf406d8b3e840b038439986f90e1a00c40498b1a81df1b3c37184a50dbd036609582a28177003c235846508b20aa40a982b3023a044c08882a506ce03bc0a38247009a0814124820b017603643bd42b58ade1cfc38480210dc50ace07080df001e054c235846500760cbc12482a9048e2cb419b83350d1a2f1c5e087350d3e0d9416e82b1040608143bd814704d202ea151c0f704ca03e209fc12d01ed00ee07080df001e04fc08e8a6514d20a8c0a980dd15f200ec101826304de09a45c280d90ef61bf439a87550ebe1d3c0bc80a118b900ee18b80e101be2be400781530552091c188846b0c9203ec2e2826904ce2d3c01d827900590ac60a9814904ba098c07d82ad840611ac12342a3827e003c0a982a901c20a8c07d846508d631d41b0835d06d21dd439b86d7004a1a22151c00f02a6038406f825d04ce052408e8b4f09822be437f827981422e1209fc00f02a60aa413c866d07760d9c39b83610eea12a409f82690f1909e600782a302a609e413181488557052412e8c34854b1fbc095845902210a8e154829d02d6051c007815305460c44324868304920aa413c856d04de09a425784ab01f61934235804d048e02ea151c00f02a6036600780e101b21a34134862a852f09a413cc2030582097c1ac834684bf1cdc3c484a50f19091e1958449064d082e070868d0e6902ee2ce80dd094e05e437e86d50eaa1d7c3a780cf00421f2c05d420584de080c20a832a840703643bd8735094a1dfa06cc0d9094e128c39f40d981b21cf2100c4d10f5904fe007846501f5036625487aa807700ec252877f0e121e34010835900a21b8a01dc7890ef603641ac80510dbd003e06e80e101be2e54007813f08fe00ec08941ff8af2202a0efc7170eaa018c376413f807604fa0aac75b0f36148c3d8403b81c2037406f8b95163e059c5d58157028e2ddc19b8155007606b42e583df07d20f943478baf174e12f4279857b0ad5055606e80e101be2e540b38bab163e0cdc5bb8147001e055405a8b6100fe0e7430a8ba7076a019431487610c7a0264309413f81ba03845d6800f01be2e5403c8ba5027e2c7c57a831f0c8506de01786e4827f003c0aa80e101ba0e741d4807f16c10496116807680f31204089402387b61aea007c15501c2037406f8b95163e003c5d28023024a2d840fd81ff175a06dc0b3847b00f22ddc19a865d174e077c5d783e9027e13343c38429053104fe23d8167027e110421384330e8e131c07386dd005e1c7a09fc167053204fa0efc0e101ba2c7c5d280d501be2e540b3847b066a2bd40aa865507a20fb41f5804103be0c241af831f0e2e1b54017874083bf) (ReplayFast.packedGroup 6 0x2cd419a8c8317a505ee003851b0a3a148c3d18759067a0f5c059c46f02f5020e00382450466037406f8289016601ac0158175173213341558ba1010611dc23c8b9f07420a1a144c0dd01be047415d8b1c823b001c121823d01aa11ec0e9828902390aee0748042856f0da402842998486091414c40a582a2058405242b389d20dea12ec28b030e00520ccc5e311ee09720bdc461033102f60bd80bc8177118405d424189de090209bc34d026d04ce23a8133022102ee27280ba856302845a642ab81be03745ba42a5816a027a151c0b50afa1c9a14bc08900290a5621a83468513079c00a428781be03745cb4285866a0c142ef408b84da077200ec08b011a0f6c00e427987960e6a13ac56f0ab5098e00a828b0339098610f819c83db0ea4594412583da0494088425f86f20df4202839a84bb0f94189424183ee06ba11fc1f5035d082e0c2816a840b061c0b54201848a066a0fec399088e0e5a0fdc23d002902f606980bc83df100433a413782e604da06dc46901b5076627b837c809f0a3c027410189d604020eac16703b104b6144812c82070f5408140ed852a03b2038c29500e106a624082ea81ff0f3c07f40a38462028a02cc28900b1067627b81b2833713dc0d84195882e0cb2043c111022604a4093808682fb0d7c028415987f210f41fb414d89e207e40d7413f8812073a068c0d1042a31ca09bc4b705f504b62b08429057104ae27581d4823313c40d985310595042627881b280fb01f45a34107847a06c2081c22b0a160d2207cc2eb06b60bb2041c08307ce316a077c407065103b621b829881b7072c275851681af0ccc3318c150fb1032e23d8167099102ee2a48512813313d411f85648113089c10f811081070f9c1b8407d961e02d45a44071886e031a035c4f700e206cc4aa828701920ec4035407189ee0a3403a80c900d710ac1be405589020fdc1fa8427075a0bb201dc43d08920d1a01bc3bf09ee032a00fc26905b1004e1b2867718e9003e0fd8112801b105c056400b88d603e2003c03b000e00340b3816502c201c400780d506ce004c2408111006e0054111800b00320b7400f400b800e00340b080d502ca003c01d807102ce0d9c01b801500261204088805504460134005405b83420d2c21e8409068a15aa02ac00f000e00340b080d502ca00ec038816706ce00dc00a80130902044410f80f8806f054c07b80f308d609a41238202802701c4003800d02ce05841b3803b02ca003c06a80e100b600dc0098055002a050c14b80f280ab00ec02a80068077001c006816502c2003c06a8129020a00ec00a401380e2001c006816702c20d9c070805b00ca059400780d500d6004c041825f002a09a40794013800e00340b380e100b60194038816106ce1e240b2800f01aa054c00a81ed002501ae0038111006f001c006816701c2016c032816100e2041c23f81090eae0d9c06b8007001a059c070805b00ca01c40b083670f121cac01b8be5160e2f7c244831f083900de003800d02ce038402d806500e205841b3872b000e00340b380e100b601943c4817d041a02643b0827300e2037406f801309a2018409081e10c3a17ea006c00701c2003423d8481006e016e03e8337066a2f7a01bc071000e003423d800f013205240a8836702961204032847f01c2037c3b087430f1209d40b9859d01ae00dc5f28a87160e2fa45ef815f09aa0c7c07e83110eea1074321864902060bd41d386830dfe30e427040378f12038401484d100562c14021831f00a20d8c3ba402b852a10dc064401381c2035c01584d1160e2dc45f4801317bd00ae0708b0516de2f9c5ee8013863e0ea4321400d80e2001c00780d501c21f0405d815302a201340878113025203b400a845f051a07ec0fe828f02320d9c02d832f0056179c2798089002601ac06d800d159a2e4458d8037171d036e0708b1515962dc401b8b6e80d7038456a8be117c62cec01bc03f09a21b7a006c0e1001a18541c283a516b9004e0708af115da2c2c0098b028057003c0a8814b006e026403880e1063e0c4432485c50d0600ac257856d00d600fc59f8b3d02b22d12035c09900e2038456c8ad702b22b7a01bc071001e05441b38153013203845838b05161a134403580370812077206bc06501c22cfc59e807d09a21e2205dc1490133051c04c4083800e003c041804d0c9a087c1524083801e001c0968129003201c40078007025a02ec005c007001e04a422c846901ae04441b3822503de07b406d80ef0106002c01f819d0255020e070808316dd04b6094822901e5020e56b803f0d8e020c5ac412b8dbe06a4397400b81c22b740058ada8133003c00380990252051405240ef81c22b245768ae9160a134404186f281b7038456c8b3f160e2dc40cd8b5a8133001c007814501320294093812b0099029606c810e813305140388007001e035404c80a501b600541b3828908f6046206dc12703a6036622c80f6814b01c4003800f01c20aa412e826104c6090463a836701f60d740ba846900862d0457282b5168902660a28071000e003c06a8099050a02941588014814b049c0ca4099800e003c06a803b00f2042c089812708f6005403282870512016e02d804381321c6402186ca8133026436880350dad026601780430e85016e0708b3d167e016c100408981c22b6c5848b4116e6))) (q (q (ReplayFast.packedGroup 6 0x1c0068759000a059c00480d501ba08f44aa80530d7a00ac00a81310f2e110421a87a700f60fcc3c3852304621e8429c84b3176d00960068005001203540b584b1004a1c7c02387590066005402986bd00561e5c21a87a70f0e09f429180730b1217043624033800a00cc02987968067037406f80330e060aac579804b81422d2a023c00d000a00240b58005000e030c35e81f9086a0a22019c00d000a00240b5800701ba037c133810709e21af40158b9f087e05ec3d34025801a002400380d501ba037c15580b501722d7c01281e9002a08f43b280930e06099c137811703621e945d084eb0ade2e72012c0070556037406f8a47148a003400e8005001203543ac8025047a09140a080150e760824037861d00ce094c12c82570ea21e9438181c5082e073a012c75901ba037c5238a45000e03540708765035631140498ba10e0608d41338015041207fc0f0400d800a001c06e80df053a090c148828b02ca0a4c3b2871f05561e9c0498703188a003402f8ba0803b007436e81770e76050c002401d800a012c3d0817902861cea002c747000a05cc0b887a100961b72002c747004a002400380d501ba037c00e86dd00661c7c017815d0c1a02c42bc8047047a090c00a820900de1d6411082230e5a1bc4002811e80df082400380e101be07840f1806900c6146c3cb86f104621e8c28f87a7085e0a62023c74701be009400e86dd00661c7c017815d0c1615dc07e80d3001203540708765007a1c0c030800d0f4a166412880670412011c00a406184d60522023c0e10e8e0094019871f01be007436e802f02ba182c2bb8765007a1c0c306857901fa034c14e80470eb201843b2800d0f4a166412880670422083c3d180a30de1011e3b28747004a007436e80330e3e00bc00380090092037c14781f10f4e2c6459b8093008e017a019c747004a007436e80d3001200cc06f802b0f4e01bc0af84b1096a12e43d0878706ba0a52037c02b0f4e165c3b2800701aa0384306860b01fa15e42bb807301160a3406180c9002a01bc0fc843f04921bc4033823b043a085402f87a305a61d42045c60d0af201cc2c786c100561e9c3ac8061018a046c21a87970f0e148c25c858880c31d6400380e101be01840f081e503660844107851b09d61e8c37883dd05c101ce00380e101be0a7c10480c300c207a41614033804a002400380d501c2037c11e824312aa00540648061041207a421a87590f0e078401986230b1e0572012c28104fe1e9c015871e803b00943a380df003a057a025c009056d009600480250e8d012600380d509ea09142b581490ad206c40d9826d043e0a3c00a401d8e8e002400380fd0d2205f402882dd0f0e11341b183690ede1de43d084b7026e0d4424184850946129c39687a30f4a1cec11783490a1200740a28116804b009415b87a0807b024c1278238803b11241b183690ef21e84251808b0f49002600380df054205b4154804b0e8e002436e81930316063c396803d00921c7c06182bd005602fc21a87a709960a0453a801c80931d1c06f80cd04fe007600e815e808f0654381403d80121b740c987a100961d1c012c4b1096a12dc3d3878706be10cc1a3401d8f42167439d80dd0c1603f4631801d0e06095c033814f0426086c01384a50ea21e8c3bc87a50a12104a00ec0ad082a105c101400980961d1c154816d01be0024396818903221cec3d080470e3e00bc13f815d0c22065c0718021004a1c0c335877880130a8403980c3055e01cc004811500961d1c0b680dd01be1c7c017827f02ba184430681970162007458e80490246047c08783550906086c23f876f07b21e8a004c00500121bc200ec04b0e8e037c0b6871f005e09fc0ae80fd022a034c15481510e7602944f1801d0eb208341648066803b1cec025874701be05b438f802f04fe057407e8073022a034c01e800713c600740d1875104a6084c033401d8e76012c3a3871f04fe1d94126801c80e704540258747055205b400380dd01be02fc0608b1d02a21cec023871f13c601ca060c04b0e8e00bc023871e817f07d40854073859201ca023c04b0e8e0a84003806b005603243d38419086a10c416087870f2e011c381407380c2034c06f802f04fe057410c861101fa1bc42d580670182083420f875900e61e5a025c2a1000e058c0c38185030606043d0873b0b3a012c064871f017e1e9c1a282b909e209143b28277049a06cc0fc801c817f0a8402581630302061436e81830e5a061c3d0859d01921c7c39d8161000e037406f8283028e1d94126801d00c202fc0a6811701e60b2e5cf8ba10afa2e6a05fc2a902da02fc05ec0a90e05007636e872d017a1bc4157801c8013000c0048c130edd02fe211828301a6001c06e8021029e180463185e918e602fc10680930eb2068c3b242c984b2095c163c7a5058b00343814219800e037407080df000a086405e811f04a609342fd87510eca18740d182c383c21d62025c1850dba061c3d083570306060421f843d0e761cb415782a902da037405687030042095c0a78607032e012c001800501221bc2160c43d055202b2023c34f02da037406f8033050212e40af86110b1e065c2d886c1008e0cec2c4802107421cec0a88b22857f037406f816102c62c7419b8b9a857b0a8406442898f0e10fc06f843702ea10c43d3879702f6) (ReplayFast.packedGroup 6 0xa2c0d9812b0355005e00380010006004c01280dd01be01bc58e8157007a0afc0fc8017173e192c33c86b68003000c009802501ba037c0378b1d02ae001c5d08c45022e0a2c10f81b505562bcc0008b9b02d60cdc00b81850306192c32488bd0ba600e401f8acf003202045a580a100b9000606e80df000e2e8406a800115e60aac27a8163002a099c1348565169612fc05087090df21294382407d963a055c5cd80cb0555018e06e87b30eba1bd43d7806300f901be003801302ca058406a806f002a079c0d981ab08ba022203ec51f16cd01be0018007007a004c0b381650006001c0fa81f70712030400382690392099c0018013008a00940ab80dd013201bc066807d012602dc384409381ba0344385876b012602e2068c0dd0aaa1bec03480a115d6028405a8ae0819b06e438a406f81ba01bc59540cb816a06b2060c007018213d408340c1800e066c0ac8002817b037405c856f164e2d941518bba817315bc5bf40b78f661da40498069970215f45be4057800e070c0f38068804b0094003808b000e071c0e5813f00ae00f2052c0a5179a2f3c1c28b50814b02943428b52814b0e1c1c18bd480af001c0e181c701aa0a2c12e80150002060c15680f6804b001c06a84f5022e18ec0d981c30516097400a8001030603dc2358025048e157c101404f83d208a403b404b81ba037c16540458026000c21586bc805b15f43a681b70e4d004e0018013000e035406e80df007a015c0e080a50292052c026821f008a099400a818b031a019c02780b7005a010c0658b1c805b037406f832f0986043c1558af3062a0c7c32485c5009600b205bc007009a13d406e80df0aca1a6c26384090a1e11ec23c83f118de2c74143839d0509013e0338007009a13d4058803b068e01941f8804f0aca1a6c287850d18de0b9c22f404f868a14bc02780f88163001c06e80df00862c9458e802903ee0d12033c0dd00cd02960038057038200f400980d501ba05640cd821f0292099400a818b031a0294033c4270852132c03340a5800e056427b83f503b6028c22480af0996131c1738342814703741fa82b90076019e02180291649015e003803d051a0a74009800701ba037c26d803d03e207cc58e82ab15e62d7c05a805180961bda009c007007a0144146801280a3001c02681c3038e035400a8151029101360cd811702b1004e003803d0026052201ec19d036613d40ac40138542001c06f828f03e2004c01283f50882109c028804300662cc433d8028804b13d408b81cb0d35004e003843d08920094019834308f2131c009846508be30c427b815880671334265846f18e9009606f84490076014433d8043003b00a4598400d8ade2f42004c1270149001627b81ae8007001c001800d006600343ac8003003a0014004800701aa038406f80250eca0404139804d0386005414882930e3e1e9c066859700ae1bc41078063007a078202bc597019a1d643b28273000e038406f80570f46084428f81e3007b187c30e857700ce00f412882c680af0f7408482e0809b0034034802580060014004800701aa090c0a08015038603cc094822d0de2002406a80070486005400180050282070c07981350ea21cec06f804d0dba02a4381802100ae2b9a006c003000a002400380d50516028c00a81c3044200343b2814101e5003600480050516035400380030146005411287a30b3607a4006871f0386088c3788751003a0384125827701a200942bb82388147071c045c147028601ce31681b080d306ac0034047800e00ce11e81c70355009638f80cd000a0a2c001801d0012001c06a80150412070c11282210ea21e8c02987a5004a09140a080f508d20682012c71f0eca024c162400d8516030a001c00701ba037c0018b1d001a00cc03a81f503ee07643cb8b1116520e94591400d800a037406f8003163a059c0068009000e035438f8025162207d40238077047a0054092822900bf11740d74025800603740038b170e3e277406f8b1d13b2003400e80050012035405b8025002a08240f3875900c61bc41188229045a1e8c3a8872d00be092c129876502821cea02fc0dd01c2037c14d8c73101617fc62f8579024206fc2a081e280a70374070825509fa056c6394025800603740038b170e3e037c58e823d0eca024c381826b04de099c39d87a503362c8c254819900d20e943ac81f71651000e006800502ae002400380d501ba00940b3800303ce07d40fb8015047a1d9402981a504d215a411b87a700be01be5dc8b69035a02d45c14053800e002400680d5004a000c0f38015000a041439681f703ea059c00e87510426030c003823d0eca092406e80e10e3e033413b805318e615dc01e823b0e061544137823700be1e9a029ca2b016a285a001c025001a00740028009000e035406e80e10eb200cc38f80cd04f6014c11e8141002a1cec104806f0c46187c30e85ff0b1a317c001875104a6019c0a781bd1456028405e4003841209ec06e80df045208ac11386f10f461cb4031859b023e048410c8003090e1b740cf87a080a70094019871f000a059c0068009008f1d9400380d501ba06cc0d5845d09e213d411b87a70112005413382690e06017c0498b8280670034004800701aa03740198765036606ac22e84f109ea03b43d38089002a099c134870300be2bdc1588b828067)) (q (ReplayFast.packedGroup 6 0x13e409f84db002200b406f801b001a009c2b78b8d063e011437e40278e121dfc013873e801b006c00b8003000e00041228011005a08f427c813f09b6090c06a8151002a070c3da8159014e001400682250ea61e5427f87ae801b037c2b7800d06421bf45c6804581422d5a00dc0070002091400d832f0466037c57f827511061ad201fc00502b100f639a813d0df9006e0038001048608f406a801b002a00d6001824502b2005c0e18005044200960a280f28037000c000801b00b2005c0a8802502c6132c266819101b1009600b800902a20abc00d800700060004122815909ee090c11e804d004a081c0d781cb027e00d201cc0df166e2ccc15a8ae2804b00440038001048a000c1fa80070002090c00880c9002e00240a88003048a056406f84050812101c09c839d076a080c074804316322cdc59880d7165d006e00b80070002090c11e80d500060914008815900720054004815109ee037c0648025003611dc0b184c9099a076c0c984d901de04bc1d58043011a2c4c571831f03bd00e60e181eb0009006e001800700020914008801b006310241fa401b800208cc003824504860044064800302b20094096804d0072006c00b8035039602ec018819106cd00e600384f7002e0004121823d01aa00240fb8bed048208ac00a40358006001c0008245002201340968243019208cc06f801b01d2010c59b8b33166215bc3a587b309721e32016c40707e9006e06f8029166200b400d4031839611a407a402d971202d45b6401b81be004c386872117b22e2404f85930d6a12942ad40178022001c00082450486000c06e80df002e0aac58e80c900620564016812d1736006c025802516be02d438c801309720814387401b8e4e1e3c00d803504161d32016c0070006000412280110062056427b82430192005c06e80df163a2e84155823d046603540168059007200f40b1801503d2013c0d7403d8106132a01cc0df01ba2e7c5af80b50e4e00e40eb8207044a011201cc007035e1c4c291851f0e3a1c8c11583cf01ca02cc170402d800e13dc06a80dd01be11dc0128b5f016a027c2c986b50aba15ec64284cd030e00540f5802d035d00c600380010022005c12282330062000a012c3b7004900c619780dd01be2c7415580070f6a05641fa813908920c541a1864f076a15cc1528b5e805b08ac29b40178022001c00082430192005c0038001000604b402c816708f607dc08940178002051c00b401983ce0494027805e802f000400b847b023a131a00bc011000e00041228243047a000c06a8019002e01e424081e707ea043c00a803b0322063c05840198022001c0008245048608f400180d503ea01dc05f822d0059005e00c80170022001c0008245048608f400180d5077a0f0427b81f7048211fc29b810d045600b600a8191031e028a00cc011000e00041228003088e0fd200bc011000e0004122823301ba1ee40188017065e0d1c1ae835f06b606a4016803f00322ca45b38b81117e02d439384b50e4100b606e871d0f3e1d143cc86db096a00bc592401981ba00fc00c8b11005a2da200cc0dd07522de45d982a31641005e00380310f7203740e880188023001c0008245048608f400180d501ba10f421384290856109401c803d0022001400b805503aa1ee401881e7002a058400cc019007e00a40748043164207b4588403f96c62edc1d48bb0802f00040018427085210ac2128039007a11040038245048608f411980d5055600fc028801502c6005a028c0010006109c214842b084a00e401e80070556004400281d70466037406f81e903d608945af8b9f163a011628380b50e4e1474391403f81ba037c0228b1d01ce010a008c007007213dc001842506f20004122801f0346109c214842b007a037406f803f045607141138539009a042c5d08b9d173e05542b78010809b051c000403f8002000c21384290856109401c803d000e0914121823d0466035400a803f009a058c0b080170555013606e80df021601140c980431639011606e80df099600a45cd403f8856060c0c7819100cd00f600384f7087e090c11e80d501be00f40e181cb002a097c0a88009003b11ac07b8183031e064402184cb003900f600384f7087e090c11e80d501be00140a2803d044200540c1818f0322010c2658029024e2cc201ec0f508d211ac12f40398006001c000824502b100c627881f708fe14f200cc0dd0e3a1e143cf8745097200d4592401781ba037c58e8b9b000e055c0b58187030a005c5af801300321e3c025802583f201fa00cc0dd01be2e6c19c8031172e1b94047804a80271c9c0098718802f02d445f8727002712cc39040018006001c06a8013008a00940378001002e058c0b480190072005401e82ab03f201440268429087e037c06e8b9f000e099c13481c9019a00fc5a582e115e605fc28e80a10e0d01460018013008a009403780df01ba000400b8019000e154458e8051173213dc0ed839d076a0a1414340518aa20dac0ac4039800e000c009804500de005c00c81e90079006601280dd01be2c745af8019007100fe21484250f3a1e7c2aa8762807305a40b1800701aa037406f82ab009a00f4579821f002a099c028401780de000c009802501ba037c00b807d16bd006605a8b74802f000c009802501ba037c0378b9b000e005c0b5829d053e) (q (ReplayFast.packedGroup 6 0xc27a800107be09142b4800f001a1a5c3384009800600041ef8007048a13d42b5800b001215a406a81170366072c147801502a205240b1805b0be2046401d8003000e09140058005001213d400083df0ad215ac06a80df005602a408b81b303960a3c00a8151029206140b1818301ee11ac02d8413014a07f429885290e721b643c987910e361c043bb8783069e166c1e1841b012a07ba005c0050006000400382450016003c0e18116801f037406f82ab07ca2e62005c007000609141308200800b0024003800309ea091406a800502ca058400a81e703650026003800309ea00041ef82450ad209a40834005800e00041ef8003048a13d42b5860500e215a406e804902920a8415480090312062c08b81b3021e07dc23d848100ca016c021850f05662c5c1f28b228007002c00e800f0226003c003801d01ba0004001801b033a090c11e8005001603540b08296801f001c00e80dd0002000c00d819d048608f41ef800d000a007c007800b01aa11ec23a847f0902005c11b810300ca00840b08015003208a40e283670022004c05e80628043000c00380dd0002006c27b83df06fa0e74005848108f6005c0108065003a0674121847f046e003c15d80288043037458b8b2b01ae2c8200ec00701ba0004001801b09ee0f7c1be80af001607dc0fa81f103ce00341e580d5003a00840ea8023085a005411e80370291008606e800300422c5c5c1801d000e000400d84f707be0df4057800b03ee003c00b8069066e1c9c3a6878f005e10b41a3835f0dc9008e23d81d3098d008600083e9003a001c06e80010006006c27b83df06fa02bc00581f703ea07c40f381d7073a003c06a8a5d14c22ef45b48b2b016a01b4393870f0bae17642c882810bc218fc35185df0a4a2ecc240810f004608cc11e81a30276026c00a87110e1a095c0b6818f042e31cc3658c630042053a011c00700020f7c06e8003003600340078715012e1bdc20880aa803b001c00581f503ae03740008003003613dc1ef837d073a055c0b38017003a0fa45b48b2b066e027200ec00b000e07c40f380d502c2005411e80dd0002000c00d819b0392099c1ef800d003e07dc0b3823703ea003c5c18b4900d2033404987b28037006c5c183e316f5006e1f48bb4801f002c003800f03e207d4061400f800e002c0078431087e110421e817500d6035400d816502c2030c03d801d08ba13ac088822d002a08f40d5814304d2024401183950266096c1f983250405007600380d5047e06cc11481fa8037001c005800f088205d400e80dd0002000c00b802b0052006c06180bf0226064423a83f280370a8463683f2801f032435e801b018a090c007845d0365007603281bb086a1af403c401b83e207d4063401797720fa45be401181ba2ef45c18b69165602d438987230a3e1c9a005c0030002037406f82ab07d22e82001c007002e070c00e800309d616f411781cc8007005c00d80070386000406f80030016088400280108007005c00d8003000e00041ef80df002213dc1be82790019006e00381c300ae04a40124003803a001c00b81c304120a9c00083df01be000c00d802709ee0df4006819b000a021407f80af01520e340a0822100ea19f401f40278002037c008401b8036007600b82a70342005c15381dd0c5e007200bc00701aa005c013823d0486005400481dd003b00041ef800701be103c00e4027800e009c0a981c700e5009e00b8031034100760068010802f00d400b801d004e001c01681b308ba00ca016c00903e231dc0a9802c806703540238086804f000406f8011003a00d400b844100020f7c00384f706fa0674216842f00720a841458149004e00cc33d402781be00a42658026803b00d400b8001000e035406f823d048600540048011000e00041ef800d0486035411e80150012054421f843d01be00f40d3837d085a10bc218801d073500f6003824301aa08f400a80090002037c01e84f7002100f6003824301aa08f400a800900020f7c06f81af002200e61be83b1075e081a01ac00701aa072c2348031047a090c00a815101f500c600381cb09d606c200bc0d5002e05440a980150286001c121815100020f7c06f803101e203ac01a801109ee0df4006819d08be0f2c0f98533015e0f0423c82e708e6009c1b38028806b07c40854031833606ac0f88010802f001c00b823d005b071c138808b00c1005e00b800701aa002400a824302ca052200bc00107be001c06a80df0006004427b837d001a006c1e58041002e0d641b180ad048e11ac07b806b0072010c0a3818304c5009e5ec83e91711005e00d80ad0002037c00b8aff04060c7c1b4803c8037001c00083df01be004400684f7010a10441c6801715fe2e345ab8bd10642028437e401781be0fa4577856f004d00460088bd707d22e1a008c3e307ca2e32006c4f706f5000e00080df17b60fa45c54001800e035406f8003000208f412182450022005c01684db003600340228035002a0544018804b15fa2f3c1908203032600f2025c031002e001c0008011048a000c3da80da8063001c0008011048a00c40014035800e00d40004045805a1ed4053403f8efe1bf43a787410f021ca43be87170b32033c141816f00a5006e00b800700020914121823d0006035400480150386079c01f400d800e0004122823d0006) (ReplayFast.packedGroup 0 0xb66000c0008007000a00240058201001d002e0048005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21606 : (runProg 6 (evenMask 217) (s21606,get4 s21606 0) p21606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h54 h57 h69 h74 h85 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u37 Z2687 37) 49) 54)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s21606 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z5306,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨Z1407,(R Z6180 u74 74),Z1407,Z1407⟩,(R u48 Z2363 48),Z3527⟩,⟨⟨Z565,Z5580,Z565,Z565⟩,⟨(R u32 Z1581 32),Z6500,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2617 113),Z3797⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5763,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1850,(R Z6982 u70 70),Z1850,Z1850⟩,Z2965,Z4161⟩,⟨⟨(R u96 Z1229 96),(R Z5958 u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,(R Z7409 u77 77),Z2144,Z2144⟩,Z3229,Z4617⟩⟩,⟨⟨⟨Z261,Z5393,Z261,Z261⟩,⟨(R u96 Z1444 96),Z6268,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2409 48),Z3575⟩,⟨⟨Z676,Z5649,Z676,Z676⟩,⟨(R u96 Z1645 96),Z6580,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2680,Z3855⟩,⟨⟨Z1011,Z5801,Z1011,Z1011⟩,⟨(R u54 Z1943 54),(R Z7086 u71 71),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3009,Z4237⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z6030 u70 70) u71 71),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2203,Z7500,Z2203,Z2203⟩,(R u112 (R u96 Z3306 96) 112),Z4693⟩⟩,⟨⟨⟨Z356,Z5453,Z356,Z356⟩,⟨(R u85 Z1501 85),(R Z6344 u77 77),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2474 112),Z3649⟩,⟨⟨Z749,Z5700,Z749,Z749⟩,⟨(R (R Z1733 u33 33) u50 50),Z6700,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2823,Z3884⟩,⟨⟨(R u85 Z1070 85),Z5827,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2024 u101 101),(R Z7125 u71 71),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3054,Z4385⟩,⟨⟨Z1333,(R Z6068 u70 70),Z1333,Z1333⟩,⟨Z2240,Z7579,Z2240,Z2240⟩,Z3339,Z4817⟩⟩,⟨⟨⟨Z512,Z5526,Z512,Z512⟩,⟨(R u96 Z1548 96),Z6399,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2550 113),Z3710⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5741,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6887 u70 70) u71 71),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2891,Z4037⟩,⟨⟨(R u85 Z1175 85),Z5856,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2070 112),Z7309,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3147,Z4521⟩,⟨⟨Z1381,(R Z6118 u71 71),Z1381,Z1381⟩,⟨(R u37 Z2303 37),Z7712,(R u37 Z2303 37),(R u37 Z2303 37)⟩,Z3445,Z5157⟩⟩⟩,⟨⟨⟨⟨Z160,Z5368,Z160,Z160⟩,⟨Z1413,(R Z6212 u74 74),Z1413,Z1413⟩,(R u112 Z2377 112),Z3536⟩,⟨⟨Z591,Z5586,Z591,Z591⟩,⟨(R u96 Z1602 96),Z6520,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2647,Z3820⟩,⟨⟨Z980,Z5772,Z980,Z980⟩,⟨Z1866,(R Z6989 u70 70),Z1866,Z1866⟩,Z2985,Z4181⟩,⟨⟨(R u96 Z1238 96),Z5966,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2159,(R Z7419 u77 77),Z2159,Z2159⟩,Z3236,Z4633⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5408,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),(R Z6294 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2430 112),Z3614⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z5678,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u96 Z1649 96),Z6600,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u54 Z2754 54),Z3861⟩,⟨⟨Z1017,Z5809,Z1017,Z1017⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z7093 u71 71),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,Z3032,Z4277⟩,⟨⟨Z1293,(R Z6038 u70 70),Z1293,Z1293⟩,⟨Z2209,Z7516,Z2209,Z2209⟩,Z3319,Z4709⟩⟩,⟨⟨⟨Z378,Z5479,Z378,Z378⟩,⟨Z1519,Z6357,Z1519,Z1519⟩,(R u112 Z2478 112),Z3661⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5706,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6720 u70 70),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2836 u117 117),Z3977⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5831,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z2028 u71 71),(R (R Z7188 u74 74) u77 77),(R Z2028 u71 71),(R Z2028 u71 71)⟩,Z3080,Z4405⟩,⟨⟨Z1340,(R Z6088 u70 70),Z1340,Z1340⟩,⟨(R u48 Z2261 48),Z7585,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385,Z4871⟩⟩,⟨⟨⟨Z531,Z5551,Z531,Z531⟩,⟨(R u96 Z1558 96),Z6407,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5746,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6906 u70 70) u74 74),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u113 Z2927 113),Z4053⟩,⟨⟨(R u85 Z1189 85),Z5863,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2076 112),Z7319,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3156 u117 117),Z4545⟩,⟨⟨Z1389,(R Z6128 u71 71),Z1389,Z1389⟩,⟨(R u37 Z2315 37),Z7728,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3460,Z5189⟩⟩⟩,⟨⟨⟨⟨Z184,Z5372,Z184,Z184⟩,⟨(R u32 Z1420 32),(R Z6232 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2387 112),Z3542⟩,⟨⟨(R Z617 u74 74),Z5622,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),Z6536,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2651 u50 50) u51 51),Z3826⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5786,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R Z7054 u71 71),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,Z2993,Z4201⟩,⟨⟨(R u96 Z1245 96),Z5986,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2183,(R Z7440 u77 77),Z2183,Z2183⟩,Z3261,Z4649⟩⟩,⟨⟨⟨Z309,Z5413,Z309,Z309⟩,⟨(R u96 Z1458 96),(R Z6300 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2434 112),Z3632⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5683,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1653 96),Z6648,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2787,Z3868⟩,⟨⟨Z1024,Z5814,Z1024,Z1024⟩,⟨(R u37 Z1980 37),(R Z7103 u71 71),(R u37 Z1980 37),(R u37 Z1980 37)⟩,Z3044,Z4305⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6046 u70 70),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2228,Z7535,Z2228,Z2228⟩,Z3324,Z4725⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5484,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1523 32),Z6364,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2484 112),Z3668⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5720,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,Z6795,Z1755,Z1755⟩,(R u54 Z2841 54),Z3993⟩,⟨⟨(R u85 Z1122 85),Z5835,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2045 48),(R Z7217 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3105,Z4449⟩,⟨⟨Z1355,(R (R Z6102 u71 71) u74 74),Z1355,Z1355⟩,⟨(R u112 Z2275 112),Z7596,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3397,Z4900⟩⟩,⟨⟨⟨Z545,Z5558,Z545,Z545⟩,⟨Z1570,Z6424,Z1570,Z1570⟩,(R u113 Z2603 113),Z3767⟩,⟨⟨Z927,Z5750,Z927,Z927⟩,⟨Z1821,(R (R Z6935 u70 70) u77 77),Z1821,Z1821⟩,(R u113 Z2934 113),Z4101⟩,⟨⟨(R u32 Z1209 32),Z5867,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7349,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3181,Z4573⟩,⟨⟨Z1397,(R Z6148 u71 71),Z1397,Z1397⟩,(R (R Z2343 u77 77) u101 101),Z3495,Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5387,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),Z6242,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2401,Z3561⟩,⟨⟨Z634,Z5644,Z634,Z634⟩,⟨(R u32 Z1629 32),Z6560,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2675,Z3842⟩,⟨⟨Z993,Z5792,Z993,Z993⟩,⟨(R u54 (R u37 Z1927 37) 54),(R (R Z7069 u71 71) u77 77),(R u54 (R u37 Z1927 37) 54),(R u54 (R u37 Z1927 37) 54)⟩,Z2998,Z4221⟩,⟨⟨Z1255,Z6016,Z1255,Z1255⟩,⟨(R Z2187 u74 74),Z7494,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u48 (R u32 Z3280 32) 48),Z4677⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5423,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1487 u21 21),(R Z6324 u77 77),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u48 Z2457 48),Z3641⟩,⟨⟨Z738,Z5690,Z738,Z738⟩,⟨(R u96 Z1657 96),Z6668,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2807,Z3875⟩,⟨⟨Z1036,Z5823,Z1036,Z1036⟩,⟨Z1996,(R Z7119 u71 71),Z1996,Z1996⟩,Z3048,Z4341⟩,⟨⟨Z1317,(R Z6058 u70 70),Z1317,Z1317⟩,⟨Z2235,Z7563,Z2235,Z2235⟩,Z3331,Z4775⟩⟩,⟨⟨⟨Z472,Z5501,Z472,Z472⟩,⟨(R u32 Z1534 32),Z6392,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2506 113),Z3701⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5727,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6835,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2876,Z4021⟩,⟨⟨Z1167,Z5848,Z1167,Z1167⟩,⟨(R u112 Z2058 112),(R Z7242 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3121,Z4493⟩,⟨⟨Z1374,(R Z6113 u71 71),Z1374,Z1374⟩,⟨(R u112 Z2285 112),Z7629,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3427,Z5072⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5563,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),Z6440,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2613 113),Z3774⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5757,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1839,(R Z6960 u70 70),Z1839,Z1839⟩,Z2946,Z4129⟩,⟨⟨(R u32 Z1216 32),Z5930,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7402 u77 77),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3210 u118 118),Z4601⟩,⟨⟨Z1402,(R Z6168 u71 71),Z1402,Z1402⟩,(R (R Z2347 u77 77) u101 101),Z3506,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5309,Z141,Z141⟩,⟨Z1408,(R Z6182 u74 74),Z1408,Z1408⟩,(R u48 Z2364 48),Z3528⟩,⟨⟨Z567,Z5582,Z567,Z567⟩,⟨(R u32 Z1582 32),Z6508,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2628,Z3810⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5764,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1854,(R Z6985 u70 70),Z1854,Z1854⟩,(R (R Z2967 u50 50) u57 57),Z4169⟩,⟨⟨(R u96 Z1232 96),(R Z5960 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2145,(R Z7410 u77 77),Z2145,Z2145⟩,Z3232,Z4621⟩⟩,⟨⟨⟨Z262,Z5394,Z262,Z262⟩,⟨(R u96 Z1445 96),Z6280,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2411 48),Z3577⟩,⟨⟨Z694,Z5658,Z694,Z694⟩,⟨(R u96 Z1646 96),Z6588,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u54 Z2748 54),Z3856⟩,⟨⟨Z1012,Z5803,Z1012,Z1012⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z7088 u71 71),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3018,Z4241⟩,⟨⟨Z1281,(R (R Z6032 u70 70) u71 71),Z1281,Z1281⟩,⟨Z2204,Z7512,Z2204,Z2204⟩,(R u112 (R u96 Z3309 96) 112),Z4697⟩⟩,⟨⟨⟨Z357,Z5473,Z357,Z357⟩,⟨(R u85 Z1503 85),(R Z6348 u77 77),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2475 112),Z3651⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5702,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6704,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2830,Z3885⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5828,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z2025 u71 71) u101 101),(R Z7126 u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,Z3075,Z4389⟩,⟨⟨Z1335,(R Z6074 u70 70),Z1335,Z1335⟩,⟨(R u48 Z2248 48),Z7581,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3352,Z4821⟩⟩,⟨⟨⟨Z518,Z5529,Z518,Z518⟩,⟨(R u96 Z1549 96),Z6400,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2551 113),Z3756⟩,⟨⟨Z883,Z5742,Z883,Z883⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6888 u70 70) u71 71),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2892 u118 118),Z4041⟩,⟨⟨(R u85 Z1178 85),Z5859,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2071 112),Z7316,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3152 u117 117),Z4529⟩,⟨⟨Z1382,(R Z6119 u71 71),Z1382,Z1382⟩,⟨(R u37 Z2312 37),Z7714,(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3446,Z5164⟩⟩⟩,⟨⟨⟨⟨Z161,Z5369,Z161,Z161⟩,⟨(R u32 Z1414 32),(R Z6220 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2378 112),Z3538⟩,⟨⟨(R Z612 u74 74),Z5615,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1603 96),Z6524,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2648,Z3821⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5779,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1869,(R Z6990 u70 70),Z1869,Z1869⟩,Z2988,Z4185⟩,⟨⟨(R u96 Z1241 96),(R Z5970 u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2162,(R Z7420 u77 77),Z2162,Z2162⟩,Z3248,Z4637⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5410,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z6295 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2431 112),Z3615⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z5679,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u96 Z1650 96),Z6632,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z3862⟩,⟨⟨Z1018,Z5811,Z1018,Z1018⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R Z7094 u71 71),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,Z3035,Z4281⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6040 u70 70),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2218,Z7518,Z2218,Z2218⟩,Z3320,Z4713⟩⟩,⟨⟨⟨Z379,Z5480,Z379,Z379⟩,⟨(R u32 Z1520 32),Z6358,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2479 112),Z3663⟩,⟨⟨(R Z775 u71 71),Z5707,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1749,Z6768,Z1749,Z1749⟩,(R Z2837 u117 117),Z3981⟩,⟨⟨Z1095,Z5832,Z1095,Z1095⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z7202 u74 74),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,Z3101,Z4413⟩,⟨⟨Z1342,(R Z6092 u70 70),Z1342,Z1342⟩,⟨(R u112 Z2269 112),Z7587,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3388,Z4875⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5554,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),Z6408,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨Z920,Z5747,Z920,Z920⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6918 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u113 Z2928 113),Z4081⟩,⟨⟨(R Z1199 u71 71),Z5864,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2083,Z7321,Z2083,Z2083⟩,(R Z3157 u117 117),Z4549⟩,⟨⟨Z1390,(R Z6130 u71 71),Z1390,Z1390⟩,Z2327,Z3462,Z5192⟩⟩⟩,⟨⟨⟨⟨Z185,Z5374,Z185,Z185⟩,⟨(R u32 Z1424 32),(R Z6234 u77 77),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2388 112),Z3555⟩,⟨⟨Z621,Z5624,Z621,Z621⟩,⟨(R u96 Z1607 96),Z6544,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2664,Z3828⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5787,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R Z7055 u71 71),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,Z2994,Z4205⟩,⟨⟨(R u96 Z1247 96),Z5992,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2184 u74 74),(R Z7441 u77 77),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3262,Z4661⟩⟩,⟨⟨⟨Z310,Z5414,Z310,Z310⟩,⟨Z1466,(R Z6306 u77 77),Z1466,Z1466⟩,(R u112 Z2435 112),Z3633⟩,⟨⟨Z724,Z5684,Z724,Z724⟩,⟨(R u96 Z1654 96),Z6652,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2795,Z3869⟩,⟨⟨Z1025,Z5815,Z1025,Z1025⟩,⟨(R u37 Z1989 37),(R Z7104 u71 71),(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z3045,Z4325⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6048 u70 70),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2229,Z7538,Z2229,Z2229⟩,Z3325,Z4729⟩⟩,⟨⟨⟨(R Z404 u71 71),Z5485,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1530 32),Z6368,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2485 112),Z3686⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5723,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6807,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u54 Z2843 54),Z4005⟩,⟨⟨(R u85 Z1126 85),Z5836,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2047 48),(R Z7220 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3108,Z4461⟩,⟨⟨(R Z1356 u74 74),(R Z6106 u71 71),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2279 112),Z7603,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3412,Z4929⟩⟩,⟨⟨⟨Z548,Z5560,Z548,Z548⟩,⟨(R u32 Z1573 32),Z6428,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2604 113),Z3769⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5751,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1822,(R Z6946 u70 70),Z1822,Z1822⟩,(R u113 Z2936 113),Z4105⟩,⟨⟨(R u32 Z1210 32),Z5869,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,Z7350,Z2110,Z2110⟩,(R Z3206 u118 118),Z4581⟩,⟨⟨Z1398,(R Z6156 u71 71),Z1398,Z1398⟩,(R Z2344 u77 77),Z3496,Z5239⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5388,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z6244,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2402 48),Z3564⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5645,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z6564,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2676,Z3847⟩,⟨⟨Z999,Z5793,Z999,Z999⟩,⟨(R u54 (R u37 Z1930 37) 54),(R (R Z7071 u71 71) u77 77),(R u54 (R u37 Z1930 37) 54),(R u54 (R u37 Z1930 37) 54)⟩,Z2999,Z4225⟩,⟨⟨(R Z1275 u9 9),Z6020,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2188 u74 74),Z7497,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u48 (R u32 Z3283 32) 48),Z4681⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5427,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1488 u21 21),(R Z6328 u77 77),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u48 Z2471 48),Z3644⟩,⟨⟨Z745,Z5692,Z745,Z745⟩,⟨(R u96 Z1658 96),Z6672,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2810 u51 51) u53 53),Z3876⟩,⟨⟨Z1037,Z5824,Z1037,Z1037⟩,⟨Z2002,(R Z7121 u71 71),Z2002,Z2002⟩,Z3050,Z4349⟩,⟨⟨Z1327,(R Z6060 u70 70),Z1327,Z1327⟩,⟨Z2236,Z7564,Z2236,Z2236⟩,Z3333,Z4779⟩⟩,⟨⟨⟨Z478,Z5503,Z478,Z478⟩,⟨(R u32 Z1535 32),Z6396,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2508 113),Z3703⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5730,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z6836,Z1765,Z1765⟩,(R Z2887 u118 118),Z4025⟩,⟨⟨Z1168,Z5849,Z1168,Z1168⟩,⟨(R u112 Z2061 112),(R Z7244 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3130 u53 53) u57 57),Z4501⟩,⟨⟨Z1375,(R Z6114 u71 71),Z1375,Z1375⟩,⟨(R u112 Z2286 112),Z7631,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3428,Z5093⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5564,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z6444,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2614 113),Z3793⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5758,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1840,(R Z6961 u70 70),Z1840,Z1840⟩,Z2958,Z4145⟩,⟨⟨(R u32 Z1218 32),Z5942,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7404 u77 77),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3211,Z4605⟩,⟨⟨Z1403,(R Z6170 u74 74),Z1403,Z1403⟩,(R u48 Z2350 48),Z3508,Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5312,Z158,Z158⟩,⟨Z1409,(R Z6190 u74 74),Z1409,Z1409⟩,(R u112 Z2375 112),Z3531⟩,⟨⟨Z588,Z5583,Z588,Z588⟩,⟨(R u96 Z1599 96),Z6512,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2645,Z3813⟩,⟨⟨Z967,Z5765,Z967,Z967⟩,⟨Z1860,(R Z6986 u70 70),Z1860,Z1860⟩,(R (R Z2968 u50 50) u57 57),Z4173⟩,⟨⟨(R u96 Z1235 96),(R Z5962 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,(R Z7412 u77 77),Z2146,Z2146⟩,Z3234,Z4625⟩⟩,⟨⟨⟨Z263,Z5399,Z263,Z263⟩,⟨(R u96 Z1446 96),Z6288,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2428 112),Z3579⟩,⟨⟨Z695,Z5661,Z695,Z695⟩,⟨(R u96 Z1647 96),Z6592,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u54 Z2749 54),Z3859⟩,⟨⟨Z1015,Z5806,Z1015,Z1015⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z7091 u71 71),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,(R (R Z3023 u51 51) u57 57),Z4245⟩,⟨⟨Z1284,(R (R Z6034 u70 70) u74 74),Z1284,Z1284⟩,⟨Z2205,Z7513,Z2205,Z2205⟩,(R u112 (R u96 Z3310 96) 112),Z4701⟩⟩,⟨⟨⟨Z359,Z5476,Z359,Z359⟩,⟨(R u85 Z1510 85),Z6349,(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u112 Z2476 112),Z3653⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5704,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6708,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2834 u117 117),Z3886⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5829,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z2026 u71 71) u101 101),(R Z7127 u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,Z3077,Z4397⟩,⟨⟨Z1337,(R Z6076 u70 70),Z1337,Z1337⟩,⟨(R u48 Z2254 48),Z7582,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3372,Z4851⟩⟩,⟨⟨⟨Z519,Z5531,Z519,Z519⟩,⟨(R u96 Z1556 96),Z6405,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2552 113),Z3758⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5743,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1796,(R (R Z6890 u70 70) u71 71),Z1796,Z1796⟩,(R u113 Z2921 113),Z4045⟩,⟨⟨(R u85 Z1185 85),Z5860,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),Z7317,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3153 u117 117),Z4533⟩,⟨⟨Z1386,(R Z6120 u71 71),Z1386,Z1386⟩,⟨(R u37 Z2313 37),Z7719,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3447,Z5167⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5370,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1418 32),(R Z6224 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2385 112),Z3539⟩,⟨⟨(R Z614 u74 74),Z5617,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1604 96),Z6528,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2649 u50 50) u51 51),Z3823⟩,⟨⟨(R Z984 u81 81),Z5784,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1870,(R Z6991 u70 70),Z1870,Z1870⟩,Z2990,Z4193⟩,⟨⟨(R u96 Z1242 96),Z5978,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,(R Z7422 u77 77),Z2167,Z2167⟩,Z3259,Z4641⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5411,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),(R Z6296 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2432 112),Z3616⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5681,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1651 96),Z6640,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u54 (R (R Z2757 u50 50) u53 53) 54),Z3863⟩,⟨⟨Z1019,Z5812,Z1019,Z1019⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z7096 u71 71),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,Z3041,Z4293⟩,⟨⟨(R Z1302 u81 81),(R (R Z6042 u70 70) u77 77),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2226,Z7520,Z2226,Z2226⟩,Z3321,Z4717⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5482,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1521 32),Z6359,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2481 112),Z3665⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5713,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,(R Z6782 u77 77),Z1750,Z1750⟩,(R Z2839 u117 117),Z3985⟩,⟨⟨(R u54 Z1114 54),Z5833,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2038 48),(R Z7214 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3103,Z4417⟩,⟨⟨Z1348,(R Z6096 u70 70),Z1348,Z1348⟩,⟨(R u112 Z2273 112),Z7590,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3393,Z4878⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5555,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),Z6412,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2574 u118 118),Z3763⟩,⟨⟨Z922,Z5748,Z922,Z922⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6921 u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u113 Z2930 113),Z4085⟩,⟨⟨Z1201,Z5865,Z1201,Z1201⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7328,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3158,Z4553⟩,⟨⟨Z1394,(R Z6132 u71 71),Z1394,Z1394⟩,Z2333,Z3465,Z5213⟩⟩⟩,⟨⟨⟨⟨Z186,Z5381,Z186,Z186⟩,⟨(R u32 Z1425 32),Z6238,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2389 112),Z3559⟩,⟨⟨Z622,Z5627,Z622,Z622⟩,⟨(R u96 Z1608 96),Z6548,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2670,Z3829⟩,⟨⟨Z989,Z5789,Z989,Z989⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R Z7057 u71 71),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,Z2995,Z4209⟩,⟨⟨Z1250,Z6004,Z1250,Z1250⟩,⟨(R Z2185 u74 74),Z7490,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3264,Z4665⟩⟩,⟨⟨⟨Z320,Z5415,Z320,Z320⟩,⟨Z1476,(R Z6308 u77 77),Z1476,Z1476⟩,(R u112 Z2436 112),Z3635⟩,⟨⟨Z735,Z5685,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6660,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2796,Z3871⟩,⟨⟨Z1029,Z5816,Z1029,Z1029⟩,⟨(R u37 Z1990 37),(R Z7105 u71 71),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3046,Z4333⟩,⟨⟨Z1307,(R Z6050 u70 70),Z1307,Z1307⟩,⟨Z2230,Z7551,Z2230,Z2230⟩,Z3326,Z4760⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5487,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1532 32),Z6380,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2487 112),Z3697⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5724,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6832,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u54 Z2852 54),Z4013⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5837,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u48 Z2048 48),(R Z7224 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3109,Z4477⟩,⟨⟨(R Z1359 u74 74),(R (R Z6110 u71 71) u77 77),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2280 112),Z7615,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3424,Z5028⟩⟩,⟨⟨⟨Z557,Z5561,Z557,Z557⟩,⟨(R u32 Z1574 32),Z6433,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2605 113),Z3771⟩,⟨⟨(R Z931 u81 81),Z5752,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1826,(R Z6948 u70 70),Z1826,Z1826⟩,(R u113 Z2937 113),Z4113⟩,⟨⟨(R u32 Z1212 32),Z5870,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2115,(R Z7398 u77 77),Z2115,Z2115⟩,Z3207,Z4589⟩,⟨⟨Z1400,(R Z6160 u71 71),Z1400,Z1400⟩,(R (R Z2345 u77 77) u101 101),Z3500,Z5267⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5389,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),Z6252,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2404 48),Z3572⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5646,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z6568,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2677,Z3852⟩,⟨⟨Z1005,Z5794,Z1005,Z1005⟩,⟨(R u37 Z1931 37),(R Z7082 u71 71),(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3005,Z4229⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z6024,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2189,Z7498,Z2189,Z2189⟩,(R u48 (R u32 Z3284 32) 48),Z4685⟩⟩,⟨⟨⟨Z353,Z5429,Z353,Z353⟩,⟨(R u85 Z1497 85),(R Z6336 u77 77),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2472 112),Z3645⟩,⟨⟨Z746,Z5696,Z746,Z746⟩,⟨Z1712,Z6692,Z1712,Z1712⟩,(R (R Z2813 u51 51) u53 53),Z3880⟩,⟨⟨Z1040,Z5825,Z1040,Z1040⟩,⟨Z2009,(R Z7122 u71 71),Z2009,Z2009⟩,Z3051,Z4353⟩,⟨⟨Z1328,(R Z6062 u70 70),Z1328,Z1328⟩,⟨Z2237,Z7566,Z2237,Z2237⟩,Z3335,Z4795⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5505,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),Z6397,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2512 113),Z3704⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6837,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2888 u118 118),Z4029⟩,⟨⟨(R Z1169 u21 21),Z5854,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2064 112),(R Z7246 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3131 u53 53) u57 57),Z4505⟩,⟨⟨Z1376,(R Z6115 u71 71),Z1376,Z1376⟩,⟨(R u112 Z2287 112),Z7699,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3433,Z5107⟩⟩,⟨⟨⟨(R Z563 u67 67),Z5574,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1579 32),Z6448,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2615 113),Z3794⟩,⟨⟨Z936,Z5759,Z936,Z936⟩,⟨Z1847,(R Z6968 u70 70),Z1847,Z1847⟩,Z2959,Z4153⟩,⟨⟨(R u32 Z1219 32),(R Z5954 u70 70),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7407 u77 77),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3222,Z4609⟩,⟨⟨Z1404,(R (R Z6174 u74 74) u77 77),Z1404,Z1404⟩,(R u48 Z2351 48),Z3510,Z5288⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5363,Z159,Z159⟩,⟨Z1411,(R Z6208 u74 74),Z1411,Z1411⟩,(R u112 Z2376 112),Z3533⟩,⟨⟨Z590,Z5585,Z590,Z590⟩,⟨(R u96 Z1601 96),Z6517,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2646,Z3816⟩,⟨⟨Z969,Z5767,Z969,Z969⟩,⟨Z1865,(R Z6988 u70 70),Z1865,Z1865⟩,Z2982,Z4177⟩,⟨⟨(R u96 Z1236 96),(R Z5964 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2156,(R Z7416 u77 77),Z2156,Z2156⟩,Z3235,Z4629⟩⟩,⟨⟨⟨Z267,Z5407,Z267,Z267⟩,⟨(R u96 Z1450 96),Z6292,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z3591⟩,⟨⟨Z697,Z5677,Z697,Z697⟩,⟨(R u96 Z1648 96),Z6596,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u54 Z2750 54),Z3860⟩,⟨⟨Z1016,Z5807,Z1016,Z1016⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z7092 u71 71),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,(R (R Z3025 u51 51) u57 57),Z4249⟩,⟨⟨Z1287,(R (R Z6036 u70 70) u74 74),Z1287,Z1287⟩,⟨Z2206,Z7515,Z2206,Z2206⟩,Z3318,Z4705⟩⟩,⟨⟨⟨Z377,Z5478,Z377,Z377⟩,⟨(R Z1515 u77 77),Z6351,(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u112 Z2477 112),Z3656⟩,⟨⟨(R Z773 u77 77),Z5705,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6712,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2835 u117 117),Z3973⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5830,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R Z2027 u71 71) u101 101),(R Z7174 u74 74),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,Z3078,Z4401⟩,⟨⟨Z1338,(R Z6080 u70 70),Z1338,Z1338⟩,⟨(R u48 Z2259 48),Z7584,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3384,Z4868⟩⟩,⟨⟨⟨Z522,Z5543,Z522,Z522⟩,⟨(R u96 Z1557 96),Z6406,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5744,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1808,(R (R Z6904 u70 70) u74 74),Z1808,Z1808⟩,(R u113 Z2924 113),Z4049⟩,⟨⟨(R u85 Z1187 85),Z5861,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2074 112),Z7318,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3155 u117 117),Z4537⟩,⟨⟨Z1388,(R Z6126 u71 71),Z1388,Z1388⟩,⟨Z2314,Z7721,Z2314,Z2314⟩,Z3452,Z5186⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5371,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1419 32),(R Z6228 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2386 112),Z3540⟩,⟨⟨Z616,Z5621,Z616,Z616⟩,⟨(R u96 Z1605 96),Z6532,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2650 u50 50) u51 51),Z3824⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5785,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R Z7039 u71 71) u74 74),(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,Z2991,Z4197⟩,⟨⟨(R u96 Z1244 96),Z5980,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,(R Z7438 u77 77),Z2170,Z2170⟩,Z3260,Z4645⟩⟩,⟨⟨⟨Z308,Z5412,Z308,Z308⟩,⟨(R u96 Z1457 96),(R Z6298 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2433 112),Z3617⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5682,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1652 96),Z6644,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u54 (R (R Z2759 u50 50) u53 53) 54),Z3866⟩,⟨⟨Z1021,Z5813,Z1021,Z1021⟩,⟨Z1977,(R Z7098 u71 71),Z1977,Z1977⟩,Z3043,Z4297⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6044 u70 70) u77 77),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2227,Z7521,Z2227,Z2227⟩,Z3322,Z4721⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5483,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1522 32),Z6360,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2482 112),Z3666⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5717,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1752,Z6793,Z1752,Z1752⟩,Z2840,Z3989⟩,⟨⟨(R Z1116 u21 21),Z5834,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2039 48),(R Z7216 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3104,Z4433⟩,⟨⟨(R Z1354 u74 74),(R Z6100 u70 70),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2274 112),Z7594,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3394,Z4879⟩⟩,⟨⟨⟨Z544,Z5557,Z544,Z544⟩,⟨(R u96 Z1561 96),Z6416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2602 113),Z3765⟩,⟨⟨Z924,Z5749,Z924,Z924⟩,⟨Z1818,(R (R Z6933 u70 70) u77 77),Z1818,Z1818⟩,(R u113 Z2933 113),Z4093⟩,⟨⟨(R u32 Z1206 32),Z5866,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7347,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u54 Z3163 54),Z4569⟩,⟨⟨Z1395,(R Z6136 u71 71),Z1395,Z1395⟩,(R Z2342 u101 101),Z3488,Z5227⟩⟩⟩,⟨⟨⟨⟨Z187,Z5386,Z187,Z187⟩,⟨(R u32 Z1426 32),Z6239,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2390 112),Z3560⟩,⟨⟨Z628,Z5628,Z628,Z628⟩,⟨(R u32 Z1627 32),Z6556,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2673,Z3830⟩,⟨⟨Z992,Z5791,Z992,Z992⟩,⟨Z1924,(R (R Z7068 u71 71) u77 77),Z1924,Z1924⟩,Z2997,Z4217⟩,⟨⟨Z1254,Z6008,Z1254,Z1254⟩,⟨(R Z2186 u74 74),Z7492,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u48 (R u32 Z3274 32) 48),Z4673⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5416,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1485,(R Z6316 u77 77),Z1485,Z1485⟩,(R u112 Z2437 112),Z3639⟩,⟨⟨Z736,Z5686,Z736,Z736⟩,⟨(R u96 Z1656 96),Z6664,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2797,Z3874⟩,⟨⟨Z1031,Z5819,Z1031,Z1031⟩,⟨(R u37 Z1993 37),(R Z7106 u71 71),(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3047,Z4337⟩,⟨⟨Z1316,(R Z6052 u70 70),Z1316,Z1316⟩,⟨Z2231,Z7562,Z2231,Z2231⟩,Z3328,Z4763⟩⟩,⟨⟨⟨Z471,Z5499,Z471,Z471⟩,⟨(R u32 Z1533 32),Z6388,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z3699⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5726,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6833,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2865,Z4017⟩,⟨⟨Z1148,Z5845,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R Z7226 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3115,Z4481⟩,⟨⟨Z1360,(R (R Z6112 u71 71) u77 77),Z1360,Z1360⟩,⟨(R u112 Z2281 112),Z7617,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3425,Z5053⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5562,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z6436,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2612 113),Z3773⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5753,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1834,(R Z6958 u70 70),Z1834,Z1834⟩,(R u113 Z2939 113),Z4121⟩,⟨⟨(R u32 Z1215 32),Z5871,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7400 u77 77),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R Z3208 u118 118),Z4593⟩,⟨⟨Z1401,(R Z6164 u71 71),Z1401,Z1401⟩,(R (R Z2346 u77 77) u101 101),Z3505,Z5277⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5391,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),Z6260,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2408 48),Z3574⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5648,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z6576,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2679,Z3854⟩,⟨⟨Z1010,Z5798,Z1010,Z1010⟩,⟨(R u54 (R u37 Z1934 37) 54),(R Z7084 u71 71),(R u54 (R u37 Z1934 37) 54),(R u54 (R u37 Z1934 37) 54)⟩,Z3006,Z4233⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z6028,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2201,Z7499,Z2201,Z2201⟩,(R u112 (R u96 Z3300 96) 112),Z4689⟩⟩,⟨⟨⟨Z354,Z5430,Z354,Z354⟩,⟨Z1499,(R Z6340 u77 77),Z1499,Z1499⟩,(R u112 Z2473 112),Z3647⟩,⟨⟨Z747,Z5699,Z747,Z747⟩,⟨Z1723,Z6696,Z1723,Z1723⟩,Z2822,Z3881⟩,⟨⟨Z1041,Z5826,Z1041,Z1041⟩,⟨Z2020,(R Z7124 u71 71),Z2020,Z2020⟩,Z3052,Z4361⟩,⟨⟨Z1329,(R Z6064 u70 70),Z1329,Z1329⟩,⟨Z2238,Z7578,Z2238,Z2238⟩,Z3337,Z4808⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5508,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),Z6398,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5738,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6838,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2890 u118 118),Z4033⟩,⟨⟨(R Z1170 u21 21),Z5855,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u112 Z2065 112),Z7307,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3134,Z4517⟩,⟨⟨Z1380,(R Z6116 u71 71),Z1380,Z1380⟩,⟨Z2295,Z7701,Z2295,Z2295⟩,Z3443,Z5147⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z5576,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1580 32),Z6496,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2616 113),Z3795⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5760,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1848,(R Z6970 u70 70),Z1848,Z1848⟩,Z2962,Z4157⟩,⟨⟨(R u32 Z1221 32),(R Z5956 u70 70),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,(R Z7408 u77 77),Z2136,Z2136⟩,Z3225,Z4613⟩,⟨⟨Z1406,(R Z6178 u74 74),Z1406,Z1406⟩,(R u48 Z2360 48),Z3512,Z5291⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21606 ok21606)
