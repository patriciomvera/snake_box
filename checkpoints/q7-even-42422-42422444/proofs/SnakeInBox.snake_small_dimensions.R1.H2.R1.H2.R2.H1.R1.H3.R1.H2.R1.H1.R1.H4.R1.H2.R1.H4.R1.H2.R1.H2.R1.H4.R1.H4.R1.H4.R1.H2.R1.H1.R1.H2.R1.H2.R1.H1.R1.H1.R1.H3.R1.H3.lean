import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 9224471044914414518380) (lf 57349)) (node (lf 121506572181645) (lf 7600959365160463040542) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459212463857270853) (lf 7231799291609604079624) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810525) (lf 9076897043945958047764) (lf 1810525) (lf 1810525))) (node (node (lf 900812294652502148) (lf 3162451) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11068532865974057410572) (lf 9298086854736732602422) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710733) (lf 81373255860236) (lf 59928551710733) (lf 59928551710733)) (node (lf 581671) (lf 882796790993436698) (lf 581671) (lf 581671))) (node (node (lf 927837190414786698) (lf 8043465042451602014224) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9002857885867424759956) (lf 725160913262510092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448465) (lf 7748308128972945932302) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 9076680881059448520742) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47830433718279) (lf 9150296715071022415900) (lf 47830433718279) (lf 47830433718279)) (node (lf 4094124085) (lf 13556596769) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415315) (lf 82473304375316) (lf 135804250415315) (lf 135804250415315)) (node (lf 1139548160517701820) (lf 135255768875116) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 4630683653) (lf 4630683653)) (node (lf 86441664369572614550798358) (lf 7600959370658021179432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5839118407) (lf 1098953083653931016) (lf 5839118407) (lf 5839118407)) (node (lf 16980353237) (lf 7305658333195195957270) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740152582149) (lf 3408225) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288719405) (lf 8043735281518988918842) (lf 3288719405) (lf 3288719405)) (node (lf 114912724033677) (lf 91268860657676) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 16509747226) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316510998665) (lf 8043618164838932889616) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 945844441963970574) (lf 105015642841239) (lf 105015642841239)) (node (lf 133605092909203) (lf 7305658328797149446158) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 9224317884044176670758) (lf 16712130803) (lf 16712130803))) (node (node (lf 100615985488019) (lf 8043600157037493141532) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 1098986072023400516) (lf 12684992669) (lf 12684992669)) (node (lf 9076798001593970114710) (lf 91269397528596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3285391) (lf 9002920932959310135346) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 2617368583) (lf 2617368583)) (node (lf 1319057) (lf 7600896326860307644468) (lf 1319057) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 137448081276936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967038159) (lf 135249997512726) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 8855392030659290234956) (lf 16174686353) (lf 16174686353)) (node (lf 12322848423588720623686) (lf 801717706465624076) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1135039063399170220) (lf 1126008766681628698) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 46731190542357) (lf 7379409281792660979736) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 1107974028952256532) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 7231925395697705566222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708208312) (lf 135251876560946) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 119307280507029) (lf 7896161312436369653788) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226783) (lf 5239505895649074839560) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 9932963860) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 9076743947946906239044) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3342663) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11678318759) (lf 8043735278220454035508) (lf 11678318759) (lf 11678318759)) (node (lf 1486230763086635018) (lf 1125974681821446152) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1826977) (lf 891795196571336726) (lf 1826977) (lf 1826977))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 9298276037806919712880) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 666610811921399822) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 108862791794726) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525703317) (lf 9150539907251877609496) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 129749620105242) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 9076689875064563744782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732084797) (lf 115462277578826) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50031738740763) (lf 7822230222052832739358) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 7748272096877392019464) (lf 1564849) (lf 1564849)) (node (lf 50033349713947) (lf 7453376399873705295892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 9076743951245441122378) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 990879889489035404) (lf 8043708244528061857822) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459212463857246212) (lf 675614717875765256) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6241869853) (lf 801723200399687702) (lf 6241869853) (lf 6241869853))) (node (node (lf 1812045835) (lf 3293523) (lf 1812045835) (lf 1812045835)) (node (lf 15906349229) (lf 9298140897932261146678) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 9076464693983683182604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032745) (lf 1062940778772611098) (lf 8121032745) (lf 8121032745))) (node (node (lf 9346855575561) (lf 6862891436130552741904) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 10805673996) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 9529671694) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 9076689888258703278118) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 8043537106642709839900) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 852001) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068499) (lf 8707538824106122330132) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056383) (lf 137455463252086) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 13221568645) (lf 13221568645)) (node (lf 999887088878010510) (lf 9298059825442386935848) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 118211393167559) (lf 747672311913824264) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353181) (lf 8707610882799672016918) (lf 16980353181) (lf 16980353181))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 8043744288718243676218) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 9076545758776975998988) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 97863514603546) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638256168252850312) (lf 9298086833846011674640) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642742935) (lf 747686058761961492) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929188018558074372242) (lf 9076545759876487626766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 1125991174495862822) (lf 16577880279) (lf 16577880279))) (node (node (lf 819742003801809042) (lf 7822257242551085383708) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341807) (lf 108862456528966) (lf 4228341807) (lf 4228341807)) (node (lf 8120901719) (lf 7453232284685629177876) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 9002956961756329164850) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 12148121733) (lf 9150422829054728552500) (lf 12148121733) (lf 12148121733)) (node (lf 114912455614601) (lf 9224173752363426136072) (lf 114912455614601) (lf 114912455614601)) (node (lf 14966972575) (lf 7748434234160559046678) (lf 14966972575) (lf 14966972575))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 168229171789875) (lf 8043735292514105196622) (lf 168229171789875) (lf 168229171789875)) (node (lf 114912858300615) (lf 9224173754562449391628) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925327) (lf 115455700910106) (lf 1925327) (lf 1925327))) (node (node (lf 46732801187861) (lf 9297870665461944008728) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 10805755926) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530389) (lf 9002812826777043746830) (lf 119311307530389) (lf 119311307530389)) (node (lf 1702428837122097210) (lf 13154189380) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7969714099905612644488) (lf 9150566931048665137180) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516153) (lf 6124949611188743929864) (lf 516153) (lf 516153)) (node (lf 14564270233) (lf 137448886583316) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 9224480030123436720196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92918464454789) (lf 3195211) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 9150548929844295155764) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455051) (lf 9224479997138087886856) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 8707773012386257649686) (lf 1777873) (lf 1777873))) (node (node (lf 81605370651179753903570950) (lf 878288798956634136) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11363716799950966136882) (lf 725156514947497992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465229) (lf 7305577264003856629774) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 129753513033766) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 6198817663272125448220) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115739) (lf 11141390374) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003002017000365523092) (lf 9076707889463073259534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792886373586534460) (lf 135253487173706) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85232590957989897477251082) (lf 6863008537417445982238) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548449) (lf 666607513386516488) (lf 1548449) (lf 1548449)) (node (lf 138003542139091) (lf 8707773011286746021908) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326231) (lf 9003074068540780544074) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 747672307484540936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369933) (lf 82470351618070) (lf 8389369933) (lf 8389369933))) (node (node (lf 5033385995) (lf 3490133) (lf 5033385995) (lf 5033385995)) (node (lf 1360121175547961358) (lf 8043699252721969889338) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 130306155323595) (lf 675616916899020812) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 11945787418) (lf 16846266603) (lf 16846266603))) (node (node (lf 82208726765350394861289480) (lf 6862900443329807499280) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855654) (lf 725160913396727822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033618231379) (lf 945833992576516110) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 8707773021182350671910) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10256777044239291973655) (lf 6862972507520915324956) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107741) (lf 16510099574) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164759) (lf 9932324884) (lf 135804116164759) (lf 135804116164759)) (node (lf 137455464071358) (lf 882803390479368242) (lf 137455464071358) (lf 137455464071358)))) (node (node (node (lf 1220741) (lf 3309875) (lf 1220741) (lf 1220741)) (node (lf 1318945) (lf 9297996777246626889772) (lf 1318945) (lf 1318945)) (node (lf 117661570228418) (lf 107761266884616) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 97866601611286) (lf 6376087583) (lf 6376087583))) (node (node (lf 86321394720907) (lf 3457393) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702701) (lf 9298140900131284402234) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 111060070252556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 945863679390810138) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161191059) (lf 7379400274593406222360) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 882786895388745748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995625029) (lf 108861181181966) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 9224480013630762303526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851410) (lf 9150422815860589019164) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 115459526295634) (lf 4228243487) (lf 4228243487)) (node (lf 5973385241) (lf 9002758786880050085908) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 1125997771565629490) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 40133852209159) (lf 40133852209159)) (node (lf 12080971908) (lf 9150485879449511854132) (lf 12080971908) (lf 12080971908)) (node (lf 7969930299079227113608) (lf 9002902895471056437256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 761945) (lf 9076599807470062682134) (lf 761945) (lf 761945))) (node (node (lf 7527046286980775231620) (lf 3277179) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 133602810945683) (lf 9298140911126400680014) (lf 133602810945683) (lf 133602810945683)) (node (lf 122609439695047) (lf 909804097522712588) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129454063665) (lf 135247849914394) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645284720644) (lf 8043591147639215128600) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639145) (lf 91270269943834) (lf 12416639145) (lf 12416639145)) (node (lf 117112149942421) (lf 7453367389375915655182) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 137452107808836) (lf 16980599003) (lf 16980599003))) (node (node (lf 17044376608779) (lf 6862963501421172195358) (lf 17044376608779) (lf 17044376608779)) (node (lf 499761) (lf 5460875831733246869512) (lf 499761) (lf 499761)) (node (lf 51133398278171) (lf 801722104512135188) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522833) (lf 9002956972751445442630) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261111941) (lf 3342667) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524455) (lf 9298239976024551850036) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478226456770) (lf 7231763265011608305676) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990891) (lf 9076743922658138800150) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 878304192522305566) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170901) (lf 9127075848) (lf 12148170901) (lf 12148170901)) (node (lf 5436448841) (lf 9002677718788222386190) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 7231925408891845099558) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309074) (lf 6862900449926877265948) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001528610995) (lf 1107976778603741222) (lf 138001528610995) (lf 138001528610995)) (node (lf 47834326425623) (lf 9076743918260092289038) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067180253) (lf 134154512400466) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 7379535385880762466334) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295642878112) (lf 666607518621007880) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 138003676356811) (lf 8707809040083765051412) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473689) (lf 1062964968028962898) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1409359877) (lf 3408169) (lf 1409359877) (lf 1409359877)) (node (lf 34636696870927) (lf 9298275992726942973982) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 909801896485797896) (lf 1630279) (lf 1630279)) (node (lf 14832853197) (lf 1125982378402201622) (lf 14832853197) (lf 14832853197))) (node (node (lf 111060205011083) (lf 3490135) (lf 111060205011083) (lf 111060205011083)) (node (lf 105015105872015) (lf 8855364999165921312826) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 9395453964) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250187) (lf 14093533210) (lf 16846250187) (lf 16846250187))) (node (node (lf 79724190736521) (lf 8855148803294062952464) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 10805690382) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823505596499) (lf 1125977980355690510) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 945847188192903206) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118207768879251) (lf 7822230220953321111580) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091067) (lf 891820489163980868) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571270) (lf 81370839990292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 7748524321546269409330) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 1543577607) (lf 1543577607)) (node (lf 270353) (lf 7600878312461798129716) (lf 270353) (lf 270353)) (node (lf 44535120453641) (lf 9127657480) (lf 44535120453641) (lf 44535120453641)) (node (lf 14967070935) (lf 115458787917846) (lf 14967070935) (lf 14967070935))) (node (node (lf 112710479093899) (lf 3178869) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686289) (lf 9150539933640156676168) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139599) (lf 134149814779916) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135039063399416012) (lf 1126007667169984538) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 945853788350218387) (lf 8043483061248158040088) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653869361651826838) (lf 945844442366623764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158293) (lf 129751902421006) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 115460666966066) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252200188107210772) (lf 8043699236229295472668) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 135250735710312) (lf 1564859) (lf 1564859)) (node (lf 14564384981) (lf 107762072190996) (lf 14564384981) (lf 14564384981)) (node (lf 3260681) (lf 7748542345840383574084) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691307015) (lf 8043708256622689763380) (lf 3691307015) (lf 3691307015)) (node (lf 972891882211803272) (lf 945830695518486536) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 106390194915959185433296928) (lf 8707745990788493377558) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43431850270731) (lf 3416479) (lf 43431850270731) (lf 43431850270731)) (node (lf 1089973376620331187) (lf 9150566961834990714964) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609439694991) (lf 1125976880844701708) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177937) (lf 1126029657402867738) (lf 16175177937) (lf 16175177937))) (node (node (lf 117108525670547) (lf 8855274908481676066840) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 108862456250394) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771093) (lf 9224254820455253835790) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 50029725442059) (lf 7822203200455068467230) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056817) (lf 6567680476157833232392) (lf 1056817) (lf 1056817)) (node (lf 67626341195859) (lf 9224173758960495902740) (lf 67626341195859) (lf 67626341195859)) (node (lf 3277077) (lf 9076861042636729712710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524425) (lf 8855274924974350483510) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478159274122) (lf 9002650696090946486284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 860231) (lf 9076861016248450646038) (lf 860231) (lf 860231))) (node (node (lf 113811198697611) (lf 5756068777307456864272) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187381) (lf 88519813693448) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 6567716508253387145230) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 9224173768856100552742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 137451705696443) (lf 13153894433) (lf 137451705696443) (lf 137451705696443)) (node (lf 103366625961301253300994070) (lf 9076861011850404134926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104127525053) (lf 16375513192) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237069837) (lf 8043618172535514284062) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 675614712641273864) (lf 1728707) (lf 1728707)) (node (lf 1126021967399051474) (lf 1125981278891212820) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3195163) (lf 1108015258624950376) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 121508719730837) (lf 8043681222930297585694) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953868503918762827780) (lf 7305586267904576503816) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241869909) (lf 9224470996535902896148) (lf 6241869909) (lf 6241869909))) (node (node (lf 900812294652559497) (lf 3195219) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686285) (lf 8043735279319965663286) (lf 11879686285) (lf 11879686285)) (node (lf 44535388872717) (lf 7748299120674179547148) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098345) (lf 891803990382395418) (lf 8121098345) (lf 8121098345))) (node (node (lf 927837191354318991) (lf 9150269686876188377104) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1499191) (lf 88520081489932) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 675618016410648590) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320661) (lf 9224254833649393369126) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47832447000599) (lf 9297870667660967264284) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 13557309514) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415303) (lf 7231799298206673846292) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139544861982818492) (lf 137454792163436) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 9463472261) (lf 9463472261)) (node (lf 86441664369572614550798350) (lf 8043681228427855724584) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5302181895) (lf 91268592222216) (lf 5302181895) (lf 5302181895)) (node (lf 14832803997) (lf 7453232285785140805654) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740957921293) (lf 3440993) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 8855392020763685584954) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 6567788564747913576460) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441600868396) (lf 16778215450) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 114908697043081) (lf 8855274904083629555728) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617327796375) (lf 88520216346638) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605361344659) (lf 747675610448707598) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 1062940778773151782) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171532435) (lf 7379535384781250838556) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 1107993271278157892) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 6567788569145960087572) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 9076707909254282559538) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 12148121769) (lf 7822257255745224917044) (lf 12148121769) (lf 12148121769)) (node (lf 114912455614661) (lf 7231925392399170682888) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827031) (lf 137449020801046) (lf 1827031) (lf 1827031))) (node (node (lf 112710479093893) (lf 3424633) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 9150539935839179931724) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 8707664920497642422284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974479) (lf 111057654333466) (lf 1974479) (lf 1974479))) (node (node (lf 29138736029701) (lf 7822131139562495524888) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825639465) (lf 1125988427461771284) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400518164) (lf 7305712371992677990414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905573990584) (lf 108864805060676) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 119307280507017) (lf 8043735265026314502172) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564847) (lf 5460866824533992112136) (lf 1564847) (lf 1564847)) (node (lf 16711885013) (lf 129752305074196) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 9224317900536851087428) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014209030) (lf 3424585) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12215189671) (lf 8855392017465150701620) (lf 12215189671) (lf 12215189671)) (node (lf 1486237360156401674) (lf 9003074032256896827400) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1810649) (lf 8707754997987748134934) (lf 1810649) (lf 1810649))) (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325255864371) (lf 88520082333708) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966972559) (lf 6124985643284297842702) (lf 14966972559) (lf 14966972559)) (node (lf 16443662547) (lf 111061815083046) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235077) (lf 8043744270026546003992) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 135250735710234) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 9224263827654508593166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727732019261) (lf 13556842570) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738707979) (lf 8043591150937750011934) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 639585920856735752) (lf 1564833) (lf 1564833)) (node (lf 67626072694811) (lf 8707754996888236507156) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227927) (lf 1062960569982451786) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 990895282853224596) (lf 7896161313535881281566) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 117111747322053) (lf 9002686722688942260232) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 882787994900316182) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033271307) (lf 3342675) (lf 5033271307) (lf 5033271307)) (node (lf 15906218125) (lf 9298276005921082507318) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 82472767504396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 1098969576328445978) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854089) (lf 7822122127965194256400) (lf 26939175854089) (lf 26939175854089)) (node (lf 65425170161687) (lf 945844441829752844) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027399313) (lf 801718802353176590) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 9224263840848648126502) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832446984199) (lf 6862963500321660567580) (lf 47832446984199) (lf 47832446984199)) (node (lf 8389107765) (lf 1319016) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631447) (lf 9002686729286012026900) (lf 122609976631447) (lf 122609976631447)) (node (lf 16846151871) (lf 7305793456577180106802) (lf 16846151871) (lf 16846151871)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 10000375941) (lf 10000375941)) (node (lf 999903581619609750) (lf 9150566937645734903848) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 963883583378350274) (lf 9076545756577952743432) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826911) (lf 9002758787979561713686) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 8855401027962940342330) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629901) (lf 97865930522636) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 1107983372787269658) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252833928) (lf 5829873772398985314328) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 9932382228) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 9224119712466432475150) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 9076861025044543668262) (lf 16577880247) (lf 16577880247))) (node (node (lf 963857191877664914) (lf 7896044218846057807900) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341791) (lf 1098987171535028294) (lf 4228341791) (lf 4228341791)) (node (lf 5973401625) (lf 7748380189865518874644) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 9076743938051301589042) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 98967590600836) (lf 9297996781644673400884) (lf 98967590600836) (lf 98967590600836)) (node (lf 119310502125705) (lf 7453367386077380771848) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826975) (lf 801723204023762966) (lf 1826975) (lf 1826975))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 168229171806259) (lf 9150539936938691559502) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858300559) (lf 7453367388276404027404) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925295) (lf 1062964968028782618) (lf 1925295) (lf 1925295))) (node (node (lf 10182836931263069331460) (lf 7379454317788934766616) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639529) (lf 945844442500841494) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 9076599803072016171022) (lf 121510330785989) (lf 121510330785989)) (node (lf 207815952777274) (lf 129755526299716) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 7969822190145161576596) (lf 9298140883638609985564) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516145) (lf 76974940848136) (lf 516145) (lf 516145)) (node (lf 16711884953) (lf 7231925398996240449556) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 7748542346939895201862) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110510650499205) (lf 3244363) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920724719606218145800) (lf 9150566944242804670516) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129207314784459) (lf 6124958620587021942796) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777825) (lf 9076707893861119770646) (lf 1777825) (lf 1777825))) (node (node (lf 81605370723245044590043142) (lf 878288799225069596) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11363716799950764785684) (lf 725157614459142152) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5436465225) (lf 7748299121773691174926) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 6346391615862070296604) (lf 117110136283269) (lf 117110136283269)) (node (lf 67624193450011) (lf 909818394999078950) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834291348) (lf 9224281842053018107918) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139105067245805) (lf 137452510462026) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10404369013426366930954) (lf 7600878300367170224158) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515697) (lf 6124985639985762959368) (lf 1515697) (lf 1515697)) (node (lf 138003542139083) (lf 9002920916466635718676) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375385) (lf 9076861044835752968266) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 106662426919044) (lf 3522847) (lf 106662426919044) (lf 106662426919044)) (node (lf 17044242358287) (lf 8855419026968287068190) (lf 17044242358287) (lf 17044242358287)) (node (lf 918844288368394372) (lf 9127018504) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6241755165) (lf 1062931982679490582) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3539285) (lf 9597722763) (lf 9597722763)) (node (lf 11142112670088899641358) (lf 8855355991966666555450) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724082829) (lf 8707538819708075819020) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 13153894426) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849072140) (lf 7379409277394614468624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 88520215707662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846528083) (lf 78072305106958) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 9002920926362240368678) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10256777044238889312262) (lf 7822203199355556839452) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12685107381) (lf 16778215457) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068487) (lf 801722100888059924) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056893) (lf 9002893911361545863218) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 13221666949) (lf 13221666949)) (node (lf 270367) (lf 8043618181331607306286) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 108860778528776) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 107762206408726) (lf 6376054863) (lf 6376054863))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702697) (lf 9150666026733141884986) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 115458116829196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 107759119400986) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 7600761203478323494936) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 882794047583322132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995624981) (lf 111060204470286) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950812216) (lf 107764085456946) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 9297996768450533867548) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 1062964971585765458) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 9076545763175022510100) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 9076861031641613434930) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 13745036271621) (lf 13745036271621)) (node (lf 12081004676) (lf 7600977391653600460852) (lf 12081004676) (lf 12081004676)) (node (lf 936859236700815496) (lf 909801898499457032) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 761937) (lf 7305793441184017317910) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582788) (lf 3309947) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 102816619585683) (lf 9150666037728258162766) (lf 102816619585683) (lf 102816619585683)) (node (lf 13893198023) (lf 9002920912068589207564) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188794928) (lf 137447141605402) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10182981059645553156100) (lf 7379535382582227583000) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639129) (lf 270362) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 882783599270068238) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 111063962566726) (lf 16846315739) (lf 16846315739))) (node (node (lf 32437673631771) (lf 8043555122140730982430) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 5534662808028219293704) (lf 466993) (lf 466993)) (node (lf 51133398212635) (lf 8707664924895688933396) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178773) (lf 9224317901636362715206) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766217) (lf 9298276004821570879540) (lf 11342766217) (lf 11342766217)) (node (lf 8043708269824413548682) (lf 7305550241306580729868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990851) (lf 1062931982680129558) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 981891931754414110) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154611) (lf 10805641224) (lf 16443154611) (lf 16443154611)) (node (lf 7583965261) (lf 9076464695083194810382) (lf 7583965261) (lf 7583965261)) (node (lf 9224480056519836713138) (lf 7748434242956652068902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 7379409283991684235292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104466222637234) (lf 1125991177113255974) (lf 104466222637234) (lf 104466222637234)) (node (lf 65426781003799) (lf 1062927584633618446) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067180221) (lf 135254024044626) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537051025429) (lf 7600896314765679738910) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 8707529810309797806088) (lf 1614019) (lf 1614019)) (node (lf 138003407855819) (lf 1062930883168501780) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 1108000964973756498) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 52228882915343) (lf 7379481348182792060968) (lf 52228882915343) (lf 52228882915343)) (node (lf 47834058006599) (lf 945830694041632776) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353243) (lf 91269531746326) (lf 16980353243) (lf 16980353243))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9150512904345811009594) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629963) (lf 76972793479180) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 851994) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 7379454313390888255504) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 801729253887852558) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410953392339) (lf 91268994875406) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 8707809049979369701414) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 8043591149838238384156) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 945863679390810145) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571222) (lf 1062930883167862804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195139) (lf 9002902918560800620594) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 1319071) (lf 7822239241346715402292) (lf 1319071) (lf 1319071)) (node (lf 48933166964745) (lf 129751499767816) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070927) (lf 10067181590) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552835723) (lf 3309941) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686381) (lf 9298113886230101524552) (lf 16174686381) (lf 16174686381)) (node (lf 52232104534087) (lf 135249326424076) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135039063399415980) (lf 909835981346619418) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1220629) (lf 9150287705672744402968) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 88520618999828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 134149948997646) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 11946229810) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84628054252200188107210760) (lf 8043708243428550230044) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 137449758998632) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 108861583835156) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 909834883848290372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10846928735012546469894) (lf 8855364995867386429492) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1663051) (lf 8707809033486695284744) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 9002893895968383074326) (lf 1827037) (lf 1827037))) (node (node (lf 17043571204103) (lf 3441021) (lf 17043571204103) (lf 17043571204103)) (node (lf 1089971177462849682) (lf 9298140914424935563348) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 13893197967) (lf 9003074034455920082956) (lf 13893197967) (lf 13893197967)) (node (lf 16175177905) (lf 1126034055449444378) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283283) (lf 7822338305145354944536) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 111061479538714) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 7453376396575170412558) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298289549712696230074) (lf 134153707094086) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738724379) (lf 8043564129339985739806) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 7231763262812585050120) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909840411) (lf 7453367392674450538516) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 9076897071433748742214) (lf 3293461) (lf 3293461)))) (node (node (node (lf 756688309946753156) (lf 3440975) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 828759099802173576) (lf 9297996782744185028662) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679437) (lf 9076437672385918910476) (lf 1679437) (lf 1679437)) (node (lf 860199) (lf 9224434968838395494422) (lf 860199) (lf 860199))) (node (node (lf 113811198828687) (lf 5829855753602429288464) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058197) (lf 1098966828892192776) (lf 12685058197) (lf 12685058197)) (node (lf 14027448525) (lf 7231799294908138962958) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 7748515307749944885286) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451571470514) (lf 13154656324) (lf 137451571470514) (lf 137451571470514)) (node (lf 103367511432038939215151126) (lf 9224480000436622770190) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548161054703836) (lf 16509747304) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736280076) (lf 8855274911780210950174) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 6124994647185017716744) (lf 1613893) (lf 1613893)) (node (lf 1126021967399051466) (lf 9003074038853966594068) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3244315) (lf 1126029657402867816) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 141837671120900) (lf 3391773) (lf 141837671120900) (lf 141837671120900)) (node (lf 121508719730829) (lf 8855337962174994251806) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459208065542299652) (lf 7453160220494521352200) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6241869901) (lf 747680004065935382) (lf 6241869901) (lf 6241869901))) (node (node (lf 1138699) (lf 3227987) (lf 1138699) (lf 1138699)) (node (lf 15906250925) (lf 9150539923744552026166) (lf 15906250925) (lf 15906250925)) (node (lf 51132458639373) (lf 666609717644263436) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161865) (lf 945847186716147738) (lf 7584161865) (lf 7584161865))) (node (node (lf 927837191354310794) (lf 5829873768000938803216) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 30239992635415) (lf 747686058225090572) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 9076473702282449567758) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 7453376409769309945894) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327047) (lf 6862945485923151052828) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094124061) (lf 14093533217) (lf 4094124061) (lf 4094124061)) (node (lf 119311441649815) (lf 7453160227091591118868) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 135256305746036) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 86441664369572614550765582) (lf 8855337967672552390696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5839052807) (lf 6567788562548890320904) (lf 5839052807) (lf 5839052807)) (node (lf 16980353229) (lf 7748380190965030502422) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143965709) (lf 3473761) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 9150539925943575281722) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 747674510937079820) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639371844329504812) (lf 882803388063301658) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 6493974569610265067656) (lf 7600959357463881646096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 135801968418983) (lf 1098966829294845966) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929206034056162730178) (lf 8707610878401625505806) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 1098969576328986662) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 7527109337371195686940) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 909835987185123398) (lf 16980091037) (lf 16980091037)) (node (lf 5973401685) (lf 7231871355800711905300) (lf 5973401685) (lf 5973401685)) (node (lf 3318163) (lf 9224281861844227407922) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 11611218053) (lf 8043618184630142189620) (lf 11611218053) (lf 11611218053)) (node (lf 119310502125765) (lf 801715507442368520) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967038111) (lf 7305712376390724501526) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439284441139) (lf 8855419052257054507084) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322848423588720623630) (lf 9002812825677532119052) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974447) (lf 1062960569982205978) (lf 1974447) (lf 1974447))) (node (node (lf 46732801155093) (lf 8043492068447412797464) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 747686058896179222) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 7453286324582622838798) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056315) (lf 111063828348996) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 8043744272225569259548) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564831) (lf 5534653800828964536328) (lf 1564831) (lf 1564831)) (node (lf 14564368537) (lf 134150351650836) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 1126007667170279492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12215238823) (lf 9150539922645040398388) (lf 12215238823) (lf 12215238823)) (node (lf 1486237360290619402) (lf 9224434961141814099976) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810641) (lf 9076689879462610255894) (lf 1810641) (lf 1810641))) (node (node (lf 43432789794827) (lf 878285499884830736) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987412501) (lf 88520216551438) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191291231262545068174) (lf 81373390077966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 115459861659686) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136316053) (lf 9150548914451132366872) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064487963) (lf 137449758998554) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003002018649834406036) (lf 7748542316153569624078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658288700) (lf 129755928952906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404224882845128286218) (lf 9150395795362336374814) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548473) (lf 9076437670186895654920) (lf 1548473) (lf 1548473)) (node (lf 67626072629275) (lf 9076689878363098628116) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277079) (lf 1098989367538286666) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 990895282853224588) (lf 8043735266125826129950) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747289221) (lf 9076473698983914684424) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369941) (lf 909809593067192342) (lf 8389369941) (lf 8389369941))) (node (node (lf 1812062219) (lf 3391829) (lf 1812062219) (lf 1812062219)) (node (lf 1062952877965025420) (lf 8043681238323460374586) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344827939109294114897932) (lf 7453160222693544607756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 1107976775717404698) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 8043483056850111528976) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633159703) (lf 88520082128908) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 891790796242763790) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 7748542329347709157414) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256632915856673923078) (lf 8043555121041219354652) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094009373) (lf 16375513121) (lf 4094009373) (lf 4094009373)) (node (lf 135804116164807) (lf 9076473705580984451092) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023647) (lf 7453367409167124955186) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1155205) (lf 3227955) (lf 1155205) (lf 1155205)) (node (lf 999903581619609742) (lf 8043618180232095678508) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113263121064130) (lf 9224119709167897591816) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087639) (lf 9076545764274534137878) (lf 6376087639) (lf 6376087639))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 8855419042361449857082) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 107761535320076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 891820483057057818) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 10805739540) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056095482002) (lf 97866064740366) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 9076897053841562697766) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386017198226) (lf 8043618171436002656284) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 1107994370789785670) (lf 4228309039) (lf 4228309039)) (node (lf 5973385289) (lf 747678908983590932) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 1062947375842918450) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 13745036271623) (lf 13745036271623)) (node (lf 12081004712) (lf 7822320306140008218676) (lf 12081004712) (lf 12081004712)) (node (lf 119310502109321) (lf 882780300735184904) (lf 119310502109321) (lf 119310502109321)) (node (lf 778333) (lf 8707664925995200561174) (lf 778333) (lf 778333))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617462112403) (lf 9298113889528636407886) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448519) (lf 8707745985290935238668) (lf 14027448519) (lf 14027448519)) (node (lf 1695919) (lf 129749620686874) (lf 1695919) (lf 1695919))) (node (node (lf 10182981046451145187332) (lf 7379508360984463310872) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8120639513) (lf 1062938032812687382) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785941) (lf 9224173755661961019406) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 134153572876356) (lf 16980599027) (lf 16980599027))) (node (node (lf 7969822190145161576584) (lf 7379454321087469649950) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056831) (lf 630578721601978376) (lf 1056831) (lf 1056831)) (node (lf 1794139) (lf 7453286327881157722132) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 9224281872839343685702) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92919001325701) (lf 3260747) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920940896786848227336) (lf 9298140896832749518900) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 120410282221707) (lf 78074720927756) (lf 120410282221707) (lf 120410282221707)) (node (lf 1712289) (lf 945838392099880982) (lf 1712289) (lf 1712289))) (node (node (lf 81605370723245044522893318) (lf 878304192388087836) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11363716799950966136852) (lf 725160912994074632) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7583965263) (lf 666610817155891214) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 135251071254566) (lf 16846315731) (lf 16846315731))) (node (node (lf 6641530511650192507012) (lf 6420178592157042720796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 67623924949019) (lf 945847192018108454) (lf 67623924949019) (lf 67623924949019)) (node (lf 1761367) (lf 945833994053369870) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 14093713490) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10404369013426501148682) (lf 8043600158137004769310) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1515681) (lf 81372987424776) (lf 1515681) (lf 1515681)) (node (lf 122610245066955) (lf 9076707892761608142868) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 9224434997425697816650) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 34636696870935) (lf 9150566932148176764958) (lf 34636696870935) (lf 34636696870935)) (node (lf 954873085387358340) (lf 882780298318921736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389369885) (lf 1098960780235325462) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 7822347331036307374138) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849541) (lf 9002686724887965515788) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056427) (lf 13288128538) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072136) (lf 7822131135164449013776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 747686058359308302) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823237144659) (lf 1098956382188814350) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027414004367540) (lf 9076707902657212792870) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10256777044239291965446) (lf 8043564128240474112028) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685107373) (lf 16778535034) (lf 12685107373) (lf 12685107373)) (node (lf 122609976533143) (lf 882786895388688404) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056889) (lf 9076680887656518287410) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1613957) (lf 3391797) (lf 1613957) (lf 1613957)) (node (lf 270365) (lf 8855274920576303972398) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 111059801817096) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376054815) (lf 108861718052886) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3506545) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702673) (lf 9298239979323086733370) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 9396092940) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 1062957271447273498) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 7822122132363240767512) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 891801246838079508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 115458251046926) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 108863597101106) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 8043681221830785957916) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 1098993765584617505) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 9224119715764967358484) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 9002902928456405270596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 1368103) (lf 9150503893848021368884) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 8707773004689676255240) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 729169) (lf 7453367393773962166294) (lf 729169) (lf 729169))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 9298239990318203011150) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 945832894541742092) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 1099008059235991578) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117108257235091) (lf 7822257240352062128152) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 1318938) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 9002893891570336563214) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315707) (lf 115462009143366) (lf 16846315707) (lf 16846315707))) (node (node (lf 50029859676187) (lf 6862972508620426952734) (lf 50029859676187) (lf 50029859676187)) (node (lf 466977) (lf 6124958618387998687240) (lf 466977) (lf 466977)) (node (lf 67626206978075) (lf 9002812830075578630164) (lf 67626206978075) (lf 67626206978075)) (node (lf 3195157) (lf 1098987168515031110) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110511187435657) (lf 3457357) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824393) (lf 7600896327959819272246) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 639588119879991308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16242262210) (lf 1098960780235964438) (lf 16242262210) (lf 16242262210))) (node (node (lf 113811198713999) (lf 981891933633462330) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573461) (lf 801729253485199368) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448785) (lf 6124994650483552600078) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 801732000116785190) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 7526983236581629083676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004373065261234) (lf 11945787425) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 65427317907479) (lf 1107963581578412046) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067049149) (lf 137453047332946) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237069845) (lf 7822257243650597011486) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630403) (lf 9002677715489687502856) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029675210) (lf 1098959680724336660) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 9003074072938827055186) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1409392645) (lf 3457321) (lf 1409392645) (lf 1409392645)) (node (lf 52231030431771) (lf 8043618178033072422952) (lf 52231030431771) (lf 52231030431771)) (node (lf 5839069255) (lf 74773770223624) (lf 5839069255) (lf 5839069255)) (node (lf 14832853149) (lf 6567788570245471715350) (lf 14832853149) (lf 14832853149))) (node (node (lf 15944059559947) (lf 3318163) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 9298086856935755857978) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 1098955282677186572) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 15838576666) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015049) (lf 7379481334988652527632) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802102669463) (lf 882794047180668942) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410819158163) (lf 6567788565847425204238) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 9002956955159259398182) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 6863008536317934354460) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058205) (lf 1062957271447273505) (lf 12685058205) (lf 12685058205)) (node (lf 9076770979996205891734) (lf 1107966880112656404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 909824988243640370) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 1319069) (lf 9150404814656219037748) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 134149546344456) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827035) (lf 129752439291926) (lf 1827035) (lf 1827035))) (node (node (lf 112709673787525) (lf 3342709) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653521) (lf 9298276015816687157320) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 137448349712396) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218401956012) (lf 945864778902454298) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 15944596496389) (lf 6641539518842936737816) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655861) (lf 1062930883167920148) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 135249460641806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437688) (lf 129754318340146) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84628054252200188107194376) (lf 9150512887853136592924) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 1108015261510713452) (lf 12819292319) (lf 12819292319)) (node (lf 16711885015) (lf 111060607123476) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 9002920942854914785348) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 9150512901047276126260) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 1098953083654569992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 9076680872263355498518) (lf 1827033) (lf 1827033))) (node (node (lf 25839664226311) (lf 3473789) (lf 25839664226311) (lf 25839664226311)) (node (lf 1089973376486105234) (lf 9298239993616737894484) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14966972615) (lf 9076897039547911536652) (lf 14966972615) (lf 14966972615)) (node (lf 132506990543024) (lf 97867675353126) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 86321931657349) (lf 9150512885654113337368) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416524441) (lf 115459526115354) (lf 12416524441) (lf 12416524441)) (node (lf 121510330671253) (lf 7748524301755060109326) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072701) (lf 135253218738246) (lf 2072701) (lf 2072701))) (node (node (lf 32437673615371) (lf 6862999530218191224862) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564861) (lf 7305550239107557474312) (lf 1564861) (lf 1564861)) (node (lf 67626341195803) (lf 882786897804951572) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326229) (lf 9224480031222948347974) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900803498022609028) (lf 3457359) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 8043708257722201391158) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 5534689831825006821388) (lf 59928551710789) (lf 59928551710789)) (node (lf 974919) (lf 11140382746) (lf 974919) (lf 974919))) (node (node (lf 783713206245908618) (lf 7822104113566684741648) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443220149) (lf 725157614727577612) (lf 16443220149) (lf 16443220149)) (node (lf 14027448521) (lf 7305586271203111387150) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 882796793409601574) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836387863) (lf 8043492070646436053020) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451705688242) (lf 13288128545) (lf 137451705688242) (lf 137451705688242)) (node (lf 103367511432038939215052822) (lf 675621309711040532) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1139548161054703804) (lf 16778215528) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663781805736230924) (lf 9150422816960100646942) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 82472499068936) (lf 46734412161093) (lf 46734412161093)) (node (lf 1126020867820241098) (lf 9076861015148939018260) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277083) (lf 1108019656671527016) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 846764701413179532) (lf 8043699237328807100446) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463588810756) (lf 7748308125674411048968) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8389369947) (lf 10066542614) (lf 8389369947) (lf 8389369947))) (node (node (lf 1006739467) (lf 3277139) (lf 1006739467) (lf 1006739467)) (node (lf 12684992653) (lf 9298113876334496874550) (lf 12684992653) (lf 12684992653)) (node (lf 59928551661581) (lf 8707529812508821061644) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121032777) (lf 91266444738586) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187857) (lf 6641530507245635469328) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 9395511308) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 747675606019424270) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 891803992664358950) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371463) (lf 7379454319987958022172) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107771) (lf 14094180434) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631495) (lf 675621314945531924) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056415) (lf 137455329034356) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122437) (lf 3506479) (lf 1122437) (lf 1122437)) (node (lf 855771900802154638) (lf 9150485872852442087464) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12027664488512367419398) (lf 7231871349203642138632) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14832738461) (lf 747680008495218710) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 9298113878533520130106) (lf 3288703017) (lf 3288703017)) (node (lf 121509793800333) (lf 9002758782482003574796) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639378441399271468) (lf 909824986230177818) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7674638256168252850316) (lf 9150512881256066826256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135801968418967) (lf 88520618360852) (lf 135801968418967) (lf 135801968418967)) (node (lf 8043744303020015894674) (lf 9002758783581515202574) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775308983) (lf 1107976775717945382) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 7600896313666168111132) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 945864784204152902) (lf 4228341815) (lf 4228341815)) (node (lf 5973401673) (lf 7305658332095684329492) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 945853785262669874) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 12148088965) (lf 8855274923874838855732) (lf 12148088965) (lf 12148088965)) (node (lf 110514274869385) (lf 9076599799773481287688) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827023) (lf 7453286328980669349910) (lf 1827023) (lf 1827023))) (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 168228903354419) (lf 9150566957436944203852) (lf 168228903354419) (lf 168228903354419)) (node (lf 12322848423588720590862) (lf 9076599801972504543244) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174932143) (lf 1098989367538040858) (lf 16174932143) (lf 16174932143))) (node (node (lf 29139004465157) (lf 9150296712871999160344) (lf 29139004465157) (lf 29139004465157)) (node (lf 8120639541) (lf 10066599958) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771155) (lf 801718805977251854) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727731871803) (lf 115461874925636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6789122479188201341064) (lf 8855419025868775440412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516157) (lf 630578716367486984) (lf 516157) (lf 516157)) (node (lf 16711885001) (lf 135249863294996) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 9076897070334237114436) (lf 3375377) (lf 3375377)))) (node (node (node (lf 84122371432581) (lf 3162443) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 9298113875234985246772) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 9076897037348888281096) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 909809595080851478) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 878287699444989976) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363464596172608782356) (lf 137449759055994) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1712209) (lf 7231790287708884205582) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 11140923430) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108525670533) (lf 9150566928849641881624) (lf 117108525670533) (lf 117108525670533)) (node (lf 67624059232283) (lf 11140382753) (lf 67624059232283) (lf 67624059232283)) (node (lf 9002984002601856041108) (lf 909805197034340366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672121417788) (lf 134153975529546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404368998033204142090) (lf 9297969747952281223198) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548465) (lf 5534689829625983565832) (lf 1548465) (lf 1548465)) (node (lf 121510733439179) (lf 909808495569223700) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293463) (lf 1107996566927245386) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 1597579) (lf 1597579)) (node (lf 8117414157133615890572) (lf 9298113863140357341214) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 954875284611965122) (lf 9224047651573859532808) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241820701) (lf 945838390623027222) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033287691) (lf 3424597) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 8855337977568157040698) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7748308127873434304524) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941739) (lf 1125991174495322138) (lf 1941739) (lf 1941739))) (node (node (lf 44533509398537) (lf 8855139796094808195088) (lf 44533509398537) (lf 44533509398537)) (node (lf 93694038668630720082395158) (lf 1098966829160628236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 909805195020681230) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 909818391173873702) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777031044749778950) (lf 9297933718055750565916) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107757) (lf 16509747233) (lf 8389107757) (lf 8389107757)) (node (lf 118211661586583) (lf 747678904554307604) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023615) (lf 7748515314347014651954) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140627843072142) (lf 8855274919476792344620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661167575234) (lf 97865662087176) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376087631) (lf 9224119716864478986262) (lf 6376087631) (lf 6376087631))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703057) (lf 9150566947541339553850) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 108861046964236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 909834881834975258) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 6862891440528599253016) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 801729254290505748) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 107761669537806) (lf 1744981) (lf 1744981)) (node (lf 1117028513516011702) (lf 9224471006431507546150) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 963870386419859607) (lf 8855274910680699322396) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 111061479784522) (lf 4228309023) (lf 4228309023)) (node (lf 8120901717) (lf 8707610881700160389140) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 1098976173398753330) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338247) (lf 3522881) (lf 40133315338247) (lf 40133315338247)) (node (lf 11544100996) (lf 8855337974269622157364) (lf 11544100996) (lf 11544100996)) (node (lf 972891882211819716) (lf 9076680864566774104072) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 778321) (lf 9002812831175090257942) (lf 778321) (lf 778321))) (node (node (lf 7527046286980976582794) (lf 3244411) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 133602945179827) (lf 9150566958536455831630) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 9076680866765797359628) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957100495022) (lf 134148204068890) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 10182981059645553180693) (lf 7600869289869380583448) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12416639157) (lf 1125988427595989014) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 7305793436785970806798) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599019) (lf 135253084520516) (lf 16980599019) (lf 16980599019))) (node (node (lf 7969822190145161560200) (lf 8043537107742221467678) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 499769) (lf 9076428662987640897544) (lf 499769) (lf 499769)) (node (lf 51133398278219) (lf 7748434233061047418900) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 945864780378947654) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110511187370117) (lf 3293515) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653543) (lf 9150666023434607001652) (lf 11879653543) (lf 11879653543)) (node (lf 129207314800843) (lf 6567680478356856487948) (lf 129207314800843) (lf 129207314800843)) (node (lf 999920078052524192) (lf 8707809041183276679190) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 87420906365067) (lf 981891931620196380) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685058227) (lf 88519813054472) (lf 12685058227) (lf 12685058227)) (node (lf 5436465169) (lf 8707529813608332689422) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 137450094542886) (lf 16846315699) (lf 16846315699))) (node (node (lf 7822122132367603810436) (lf 6641539521041959993372) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001394393267) (lf 1098969579348983846) (lf 138001394393267) (lf 138001394393267)) (node (lf 65426781003847) (lf 9002956941965119864846) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 129756465823826) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 9297978755151535980574) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 7748299118475156291592) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 9224281845351552991252) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424537) (lf 9076897073632771997770) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 52228882915351) (lf 9298140884738121613342) (lf 52228882915351) (lf 52228882915351)) (node (lf 954875284410613892) (lf 891787497707880456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832853205) (lf 1107967979624284182) (lf 14832853205) (lf 14832853205))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 11879702695) (lf 8043708259921224646714) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 747674506507796492) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925323) (lf 13556596762) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957911) (lf 9529729038) (lf 101717107957911) (lf 101717107957911)) (node (lf 185823505580115) (lf 1107963581577773070) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135041812513849524) (lf 9224281855247157641254) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615582834835) (lf 6862999529118679597084) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107357) (lf 945853789087875122) (lf 12685107357) (lf 12685107357)) (node (lf 135804116066455) (lf 909808493555564564) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056881) (lf 9224254840246463135794) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 270361) (lf 7600959373956556062766) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 115457848393736) (lf 40136939708425) (lf 40136939708425)) (node (lf 6375989279) (lf 111060741341206) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049483) (lf 3539313) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879686313) (lf 9298276008120105762874) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139655) (lf 129751768203276) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127393965) (lf 1107993268392067098) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161436819) (lf 7895909108658213191704) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 945837291111456788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 46734814781461) (lf 9530310670) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 111062620389426) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945346069) (lf 7822338307344378200092) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325087) (lf 1108000967859552338) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 97866467393556) (lf 8120901657) (lf 8120901657)) (node (lf 3227913) (lf 9076689904751377694788) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 7822347327737772490804) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211819656) (lf 9224281838754483224584) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1056857) (lf 882787997316579350) (lf 1056857) (lf 1056857))) (node (node (lf 17043571204107) (lf 3391869) (lf 17043571204107) (lf 17043571204107)) (node (lf 837769598330101906) (lf 9298276019115222040654) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14966972619) (lf 1107962482066784268) (lf 14966972619) (lf 14966972619)) (node (lf 111225898279994892218925104) (lf 1108015258624950298) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 99516339626131) (lf 8043618169236979400728) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622761) (lf 97867339808794) (lf 12416622761) (lf 12416622761)) (node (lf 119311307415701) (lf 9076680867865308987406) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846250203) (lf 13288407110) (lf 16846250203) (lf 16846250203))) (node (node (lf 32437539397643) (lf 7379481342685233922078) (lf 32437539397643) (lf 32437539397643)) (node (lf 401441) (lf 78074452492296) (lf 401441) (lf 401441)) (node (lf 52232909905995) (lf 9076599806370551054356) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 1126008766681907270) (lf 3227925) (lf 3227925)))) (node (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653513) (lf 8043618185729653817398) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 8707502790911056789516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974953) (lf 1107967979624923158) (lf 974953) (lf 974953))) (node (node (lf 113810124955787) (lf 1080971125435793466) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622741) (lf 945844441561317384) (lf 12416622741) (lf 12416622741)) (node (lf 5436416017) (lf 82472901722126) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 9076599816266155704358) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7822230220957885309060) (lf 7600770212876601507868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004373065261234) (lf 11946696754) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103367511432038939215151174) (lf 1125977980356329486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664527037) (lf 15838576744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537051025421) (lf 7896044219945569435678) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663171) (lf 9076464691784659927048) (lf 1663171) (lf 1663171)) (node (lf 999920078253867210) (lf 1107966880113295380) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 9076897078030818508882) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 86441664234464075638292494) (lf 8855274917277769089064) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4899528711) (lf 1062924286098096136) (lf 4899528711) (lf 4899528711)) (node (lf 14832804045) (lf 7231871356900223533078) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740152582155) (lf 3375457) (lf 24740152582155) (lf 24740152582155)) (node (lf 855780697969049742) (lf 7896161328929044070458) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886871693) (lf 1107962482066145292) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 16375513114) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 8855247882485865283600) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642841255) (lf 891801246435426318) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410953375891) (lf 7231871352502177021966) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440148023) (lf 9076743931454231822374) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782161559) (lf 7822239228152575868956) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 1098986069003108385) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061472918) (lf 1125981278890573844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 8707773027779420438578) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 1543626759) (lf 1543626759)) (node (lf 1319065) (lf 9297978767246163886132) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 135249057988616) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070879) (lf 134150485868566) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 9150512914241415659596) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 7231925394598193938444) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135037413930401964) (lf 108858631045146) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 29139004497941) (lf 6862900447727854010392) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 1098959680723755028) (lf 3825655833) (lf 3825655833)) (node (lf 102762089264516544363790356) (lf 137448483930126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521802424) (lf 134152364916786) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84122774184073) (lf 9298086840443081441308) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 1126029660020228204) (lf 1564855) (lf 1564855)) (node (lf 14564384921) (lf 115458653700116) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 9224281871739832057924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100067236446375) (lf 9298086853637220974644) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360290627659) (lf 1107960283043528712) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1827025) (lf 9224254824853300346902) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376620322962) (lf 9298276022413756923988) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 122609439662223) (lf 5534689832924518449166) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 9298086838244058185752) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 10805379098) (lf 16711622825) (lf 16711622825)) (node (lf 134704470204565) (lf 891790798524825614) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084845) (lf 137452242026566) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50029859659787) (lf 7600869293167915466782) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564857) (lf 7453124191697502322696) (lf 1564857) (lf 1564857)) (node (lf 67626072694859) (lf 9076680871163843870740) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162391) (lf 9002956974950468698186) (lf 3162391) (lf 3162391)))) (node (node (node (lf 900812294115631236) (lf 3539279) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11068532865974057410572) (lf 9150512902146787754038) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 42336231399437) (lf 6124985642184786214924) (lf 42336231399437) (lf 42336231399437)) (node (lf 974887) (lf 801731996492808218) (lf 974887) (lf 974887))) (node (node (lf 927828394321764490) (lf 7895891089861657165840) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16443154581) (lf 639588121557712908) (lf 16443154581) (lf 16443154581)) (node (lf 16174948559) (lf 7453160223793056235534) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 9002893904764476096550) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 30238247673863) (lf 8855148809891132719132) (lf 30238247673863) (lf 30238247673863)) (node (lf 1548349) (lf 13288874054) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 6124994653782087483412) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548161054572732) (lf 134156257230956) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 9297996769550045495326) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336097181701) (lf 6567716504954852261896) (lf 42336097181701) (lf 42336097181701)) (node (lf 1126021967331868874) (lf 9224434967738883866644) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293467) (lf 1126035154961088616) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p31723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc0e441cb847e072a239c3f708e511de1fb8476845b08ec116508f847e4472105c61d0415230e1d0908e9037231440d484f87b61964461884e908b21141ed514587b62144427514389c22222471c093023203323e2c08d0f8920964718824a2830b9429c8a56a27f00a422b479f8f3e001289ec363204d234645788d09457004c0b181aa944728ac3458a22a27714640488886a27302442f28464a26f0c8c0d851358e9640fc28c501181c2038c4ed492593ae24923e2c213007e03b400290110f8944ce11a8141069206f2898c0590552028c87947058e0a19d2897c2b9024d1156321859888a7114c334845489cb13ec272512d80460094104512b8a06186433746d58f2e1b52894c50b024d449e38791258c421dfa891c35b0e161cfa107c23d041d448615c828ca23f0e443b34177901a1faa0b8c177001205c288ec19f06a6441a88dc65b0cbe12c288cc5bb0c82445e27e866ea22b0ff4278848ca1cb19648728224a1bf1adc86f51138472029430981fca22308d41c680a303f9443e1f483e70a0e02fc095510d8f26183437e8768a2171b8c1fc81310aa614aa3e6c34d0b6e19643e681b8a213025423951078b7e072a882c0330025440e24c834b812a032a136c34b04d91f3e45487cea2030abc27c8112a083163c0d5500387ea00a42238412901722a4405416b8dbe19d20adc15b02d6004a409c3f5026a1b8c80147b18f62204a36bd0410dad43fe1b6902685cf0abc09f82e6a1fb111c03e50fb804a004a87cc6f9068e0bb287bc2370c2a04fc87550f5914643d240ec8b31039437611b90dc8fdf23143f7484990920f6a40fc81f11b21f2287ac6110cb143ce11b81bd022e22463f788c50f951ebe3d7889090831ec4420483b91aa238c41d5093846a0754318909303f51fce45487f2a1e31a3c35d50ef812e004a876c19f20b143ae1c881fca1d304c429450c78df2431a873c65902261eb445250e5901a227a871c6590f9b1fbc46288a28f5b1eb43e6480d91c62032870c3f321bf00cc20b50dd837a20140fe50db84e6094286cc51520460b1a86bc1bf025a06b2868c3f30abe43423e8c7b10fa1435609b8012a1a70bfc0188252900b201446c87ec91631eb445848659166219241ac02300251ea63d48834882b00d420a50d1806a105a867c02b0025433600d8404a197025400950c9855e13e436b50c787161da246bc8d911ad216e44e885aa18b1b8c33a47f58f621fd2038c0710025430e0478460a1831464443c005110e22bc3cf50bf836a42f600280610f321ece46587b2a177163c44450b98bbe145a85bc6470cdd263e30e820c871f0e3c1c38383131d0e3e4c5838f136511462818450a16b424c0fe50b38c4642aa105c39d047a055c10550b1847a18748524835906a0bb2857c2b304ba09ea856c397215708f41055099a13217da854c6e10ce9429e158828c88a3102c22850a58c7619ba84ac3f309fa18ec84f90950cde119c2e08416a147102c30f84aea1432d0433b8b3aa13f185c30c8416a13b1b9c82444e588ce1392423c84707b5426e16e86f10dca159284ac4fd212a19ba84cc5270a5228de37685fa9403119c25849d79402038c07089d69403280406f8a36a12f0fcc20a4229847608a284ac44509c9408637582dc91871ec4455433184ba0cc23f0d0210fc11eae3d588c2a127196440288d91141424646c881e85cf0e9c173508f847a189c063820c911b236444648a78f5e229c32c508d871e18443508281091a208443bc8a910ed422e3fc9087919a1f82173c381067a0b141ed908705cd422646c8834a10f20d446c8846a10b171c3a0508386da24fa840c51720ff07b444287fb917e1fea83ec66308b141ee28486dca0f31a4435f437186e20c7c37782de9293252437c8946a0ef1a4435e4837918a20da83ac6e70ce9071e11f81c6844f08ec11350738b8241c6281906f88161162836c6910ce941ae59483f0a0d30ecc1b9506787ea004a832c2f720c709c4128505f82da417c80d50618a3240d681a87e0a0bf171482c505d85e205b2596cb2d07e1416e3778674839b08fc2e481cca0b308fc0e6505784760edc11350558a2e414e231905190d62212827c00303da1d243ff889d11a5411e1c89046a09b22fc3e2504b8dde412634a867488570fd421550478f2618541ed81fd108e411646c8804a0871e5c36a904187b622c4459884a8d471e4c3cb86a28f43000c0f687fd0f4221b4232503f910a233e45f88cea07b19ec79d503b8dd619d2218c00f08612256471889490f3238c43c488987ea10c23d2c51711121c043d288ba915b232c45647e5915e1f92809d01308c91e763ce8004a03f024c80f47a3800a1e943d147c3919a1f0a81cc58f036140de0188012a06b2334441486b917e21aa429c853119620a2819c3f7005e126420b5031a01622023e9c8cb0fa540be04481f103d540b616490230a2d40ae44e8888a05322bc44350278a3240961659023911222744185021919a20aa80fc02f002540760f8801d02a5406e0188174a0330c1c16550178262405a3dec8cb0f79405e019855102e920be457882ea02b118c809c00510d6404645f879ca01b4034202486f913a21ba807c47d08c54036433900b9196214a804c09302320402803c13705bd4016049801290bf233442f50038b1e14b240ac8cd1029) (ReplayFast.packedGroup 6 0x1a0c562526d864606a2471c02311c549ae2f08516a4d321ac933c09108c9499629a8406a1ff178c87f5263812e0412845c213007e02340f6908b032949864fb89e9030624fa92fc08d234d497604a849908e9496e02c90f2a4b30a7491c51518122454292bc6ed24ab0fd482452538dce166a928c03308254936013924c844308843d88658a49f15b428c524d84e6093a925c3f90ce949263478674a48f14d42895245a3b6144a921c1370a5949060d0822a8493002412482dca47f13b491ec8d7109948ee23d852f21d5456e043915aa25f021c897523984e6098291bc691215148d63498474a4670d543a05231841208341ce8172a45f188c1cb820ca45b185c2fd522b845608b409690eea4531bbc09782f105b9489e01a8412a44b0e841465223878208b2910c07906ba073a90fc5c10b7210aa58ecb1d0cdd487608280ff24370ad409542cd859a092a8acc28f22b1486622c865f0b35485e1dd83348f831f044385215870e1d94909c8d7108d48462b985149813361c00c8c08a41f11f420484630a5e1734295520d85e24712905c271062a098a904c6490459481e15b828ca40b1e7c3fe81e6a4070d7c8425201845604128ffc39b05620fc28fecb0b07e147ee5ae83f0a3f314d438051f7860e0b1a8f2c03523ca0afc20985058a0a1b728fac5990355477e29a8db0a357477c42b886b08c212d48d58888a2e31bbc1779170a3e716fc2cc51f1886e3072186c573061913fe27f842ca2e700ec8b951ef887e43328f6c86b08c547ae1ab827aa3d30bcc16d51e78ada22228f2c03520f60afc15d824ea3c700848c390dea3ab15cc8ea51e1805a40128efc401086610bc8d5c56d2355477628a91db886647662b6842ea3af11ec20b51d5861245e28e9c01b00721e728e8c47d081144ce3ce91a710d644ca429c8530591473e16580d3905e1e7a067c0d3000e033a8e6c4cd2319472e8a98464a3930d5439f51c786120b2a8e2c13705b94676216919d085d0cee223842e866f0cec1ef8336a3871734295852f2383461c20451bf80721e9a8dec0210f4d46c62a78416a26744cc23045efa36214aa2f4c5e90bde19ba8ddc02f082546e633f91b78cee3bf28dac54f236714a48d8c009082d46be376852ca35b402c20251ab8a2a2214440886b201611848998400a353221428a51a7a30e10128d2c03900321e7a8d1c4652343414428b519f8d2a447a8cec4dd0b35466e01b8cfaa29f17848a75199a0a211928cbc8870a290c361868045032946562198400a327222421784b50866403423051918052111c84b518f869a213a8c6c4430859462e8438194a31320441ed5187a01600128c2c01d0f45460e181826704c5460621f8c16a2ff09cc125517d8e621bfa8bdd0db04e60bf4130826307760fc28bcc1b5003200e40c987e50f3d45de3d18831058d45d63ae86a6a2e700643d3517186de0b728b7c3510669418e17c9062a2db0b94163516b8b9605ca8b4c2fb04a5459e3a68674a2cb230446b8764a2c70a5c8b0c26f04c1457e01684a7082d433623e90cca2bb14d4200515b821202b286fc47d0a6e437a8acc30304c9455e23291558ada454e25a8888a2a31784216842f096a15b48a7c46520a223628a6c4b510d611928a5c29d04c14526270842ca28f14e417290d8a26710cc898c4b5085942d629b90b4a25f00dc08480170f3a1efc056511f87e642a288ac69507ea42a287cc1bf02dd43ae01a8416a1bf008420450c7806a094a85ac02121271454823d031081128ae240846091b3178428c48cd8da6232e45888a0918b18642fc48bf825a28aa45cc235216922ce27b91308f9b08dc3e648af8c12424a455c235208d22a62d89132914b0fcc86f438b871643e2305c60b222922763c9911e91331e548634851846a43aa198c35106611cde3ca87368e6b1e5439a41fb846a07ea0fec23503f9044611c81108e671e5439941178472045a089c239022506f611b81bc837308dc0dc41bb846e06ea3b2c7930ec91da63c987688ecf1e4c3b346d38f2e1b4a411c8511045210e4548898902322a440847a790861e9a419c8431065200642188008fd3210c3f447dd90861f723e0c8430f811eee42187ba8fff22743ff47e7913a1f9a3edc89d0fb521f6459887c90eb22cc43a4897918a225a447c8c5111d218e4628862907b231441e487391b221ca3fec8af0ff91f6645787d88f7f22fc3df47b5919a1ed2451c8cb1171196645586589143229432c489f91461962426c8a10cb1212e44f865887b721341ed479990960f6a002c79900091e9e3d380048f371e6c002501f87e6407a10fc233043d08861198220844708cc111411584720452112c233044944b611e912c89cb18ec2725129848244ba88ec2412251440e0179102a20f08fc883510987ee4422886c38b2219440611c9100a1931e5c86450db804e436a874c3f921d1427e1f9909e88a31704228498f847a263a851c50321454196018906482570904095412584820492094c2410251104e1f98412824f09040934209847a0822103c23d040d083611e820c88eb0fdc23a422f847608ba115c23b045510461f98410882f0fcc20b452987f214a2293c3f90a4d14961fc8524881f0fcc207442f87ea10ba216c3f5085914ae1fc852a8a5b0fe4296447187ee11c223cc3f708f1073e11f81ce8393)) (q (ReplayFast.packedGroup 6 0x26b44e589c9121a24e44e3836706d64f3e3c9834d0b6e0abc27c91451193232445b87330ebe1b4a9e6c9c903a628529e5c1d30c2a285a4a2c23b047a08fc4a281d312714f2636e8aaca78f19b41f786dca78b04543d68798a31305ec19f918904494a0694089fea7871264017925d08ee4ccc84a8412a78310b444484330ada4cf29dfc61d255d49a69348884a63b4eac98e4973846a08e4119890500ea25ca9dec571031d4eee3fd81e6a7730d640b285c5039d031e063820e8e1b0d6c3868742a76f0ae409553b5811a1e9a9d9c5550ab619ba9d8c49708ed4ebe4458518a75b0cbc978514f8122453a9d5c42f09fa22229d4c0010426063283fd34b0bc641fa9d3c47709f611e29d2c6910dc21dac3ad53a380521042961c28b269a12a435e92c30d7d43161fc90c4a7431544870539f8f3e1f64417815303b60b229cec87108c94e6e2978174a733101c42c9029271d4e5e3258790a61b186420a850326194e5617986e50e2d4e4e24c8472a5b30ecc12992d904a14e462229096a71f14dc28b538d8d2e11e220ac3f308294e2e0119004a07f145c81f8748a71348d431d847697732dc433d8bb8a70719b433384ad27054e1e00480caa70b19e45865383848208f401680caa703134c5ac527387da08ec1f1823f035249cc0d5537f85e609429bbc02700f94dd69bb9374a48f14d499d9246a6fb15cc813537b8ada06aa965c00325954de63af87a4a28f0c148a353778112021c589537595fa02345815373848208ec07f5371848208ec9b7c4d501fd4db6219807ca6d7134c23a5365a6d62c649b2808516aa02245848241047a08ec01680cb08ce03fa9b5c08d16a94da601580caa08308ec11f813520814d9e3408b58a6cb2e0c0488b54a6c72dfc21b8af2a6c32db43408ba6a6bf20344014b1d8cd619843368667163a14dc5904b6396b219f45b1535d805a2c229adc7ef109120161e383c9100a07f29acc3e907c60de29abc3910ec94d5626d80fea6a71b9416d5275a4ea20c298bc501262d4d461ab834f04c54d3e338839b073e1afa028c7db10b61e8c0a88051080d4d36016828b04a549e630b863924f14d2e2f18518a69301ec040850b22514b5e1a7825091230abc27c86d48b430d342db81bb112204522cec5a10cba1672857c351215d415e1a68732876f04dc37892d705be415c1db822d0b164d2296bc6f1026e0ef496b822d269318fc29653478bc6145a9a2c5c10b7210ba9a1c5fd0bf618ec9a0c58711110b461688252a67f0a2414283f085070a0c14383f0a67b145499dd031080d4ce626784df266219bc99bc445085d449e1cf9126a66b0e740645333812e135423a533187ea10a488c92270c3e1052997c8890d9e1a5494e44ffa0f613fc36e532d885a22242dd8458a6571a6483a48a5914a1c62994c69709b611d2993c32904c94c962b88514a6471f7442e53218656099298fc35304c54c7622c842ea6370f14325822ca633186c3c0507d8a0641f42595317856a03d40935315886a1012965c53525954c4e31e87590f214c462e385c308294c3e32383bf0f214c3631c866f0b7616e420a5119a232190420a85b90cdd445e01a841708ee489c2e0863b0c2e445a985c42d11124b7e31c92dea613191491153078ebe1c02982c5df23454c0e91e8764841f189c10753018f6a215420352ff8fba054a97ec623041d4bee1298357049d4be6013827904a14bde2dc859ea5eb200443852f3804e09cc97652f1853a0992977c61f0cdd4a4617d9290a5db093c1cd8250a5d7165c0d6517f804e45fa974c073039d4b9e2de87428f771eec42e52e586ba06a2971c1b500c14b861d183f0a5bf16ec89552dda0a21462861c85710d6430a96dc495088a19ba96cc35125a94b5e1de81a70c8a08ba96ac2b7072a0fc2969c7dd11154b462848456a59b090411f802725994b3e0f88aeca4db08ec11f926ca59b09cc03d505d806208f411f812f20b94b2e20492c9a062145a963c23d047e04bc0b752c58de214a2961c035073e1ac48938416a5831aec35e839f0c4a1dfa95fc131004a154487090970a5214ac226863922554af63228228a57700bc2239003212e10bc21684a709f616e4320866ea57317cc23b52b78dde0b7295ac3b70c7e08aa959c2f305b14ac637782daa55f0e8485551c9812e1a6423b435586aa1d0a393c72723914ab62de8740a5570e6c1ca83e507ba0cd48e2859aa55304d42c886e90a514a9e1af8742a54b424413f52a3868e1be4399529d8c864a72950c103253f19140d383bd04554a761df872d0f2148d624b9234a5370e8c35b8780a533172c1b081cea52f0b0409552958b7617240d652938b96072a948c1ff005605b2947c5971111201640281b88e0f1c1c1cf86750d2a1e02946c5f30dda11dc006852aa37712a48dd528b81a2032c15c8128a513198c100854d22ab05d40b7835920b10df634b8095093a11d2076c03f0f86421c076915503290dee1bd83dd06f94a1e0cc9106a50b49c450b528386da2ac2940c1d5136549fe1fb927d8d2e19d293dc27304c5424e8d287e50319274e29a909293a326e450381d3152125ae4b589d303b6274293cc51b0bed49563779254a4ef00d412750bf803200e485f524f88ca12d492788888a274554289527590b6101a939c597066549c655881d3139549be2c7852c958b) (ReplayFast.packedGroup 6 0x26c42ea857b133a26ac0bd85ab21c91c3e2db870e939708f447683e90cce181c30189b31352205e38287828e1f090411e890909f20abc3cb866b046219b4453884b0cb222d443c87d10daa131c08a868b0832012c22b89a28a7f090411e818303aa242447681df1192043c1e58219042a0ec41d78991133a1b142ea89af136213e42d0804d00ae014c3d18985102e14fc12e825b16e61b2c3c2870e91e70ec4136c6c51465060e0c1866d07de09b49e4489b952e1b1c51945dda2ca1cda136c23f0306255c1368aaf0b6e0d342ee823d135a0904490823b13f208c415784f9113607e41c4838d03e607dc5228a2d21e622a602b82431439226e11f89570482248411d89f9043208541d883af0b4228cc53b88938096015c8578a1c83f3224c27c82af109e0f6c0fa81f90f9e1fcc88082130371224e15788928f9b0abc2db834d07221f34449c21d0436085c1ed87cf0fe64f3a3e6c3910c2a13e415785b7069a213c32c8219042a1f4488081f10f9909b62ee8183047e255c136833f11e517760c1866d07de1e5c9e4426d83062724449826d047e255c11e89ad0482248411d89f9021e19ac1f6823107b6211c3f988d71136287402b88a9154217743a1489b83062724449826d0482248408793c7113613e455649c9847627e41d788f38baa29da449c23d030626b411d89f907d2199c1c48391148a224c938489b847e255c11e89ad047627e4335823107b6211c3f988d7254e1774550860f0b6205044278217037120763f987cf0b6a1d8a2eec6f50e1249c430a876484db090449082af278e2ab20c1c23b128a060c0e9826d0b5616dc5088a150af719ac1f684b18e461d021a4c23b074e17544f6426d8476060c0e98241122e0e144a282310962273c02b82ad0692226c509879709f215ec1d389ed0baa285434685dd022e1f2c40d826c8bbb0d24156805703e206f43f8881d04d915ee1a482ad00ae0f6c2bd87cf0bb9226e120823b122e08c436186c51412040c4ed84ef20220ea457293c4896308ec0c181d3128a12c419f834d13da175450a48938e161e0a422c66b07da1d022eac66b07da1c943a044b18306074c11d88f3021e12c41d483a713b627b412e86c5142614fc36585d50e1f19841f683e30f220ccc377875a8bab08ec3c28725142a1a0c5dd453f87d2199c3c087830e9e42a2258c18303a6090411d891709620abc29f44b18306074c2ea823b070a043c3358231228a238425889e30e1e285495386f50e164f2c3b28a168e1f060c0e9823b0962278c4a28241122e08c42ea838510921fbc1ed87cf0ec64f1c509880b228a224c47081d707d2199c42287830dea1c3c506860f112d12c6118818303a617541c288490fde251409f84b10379225e0a081bd2226150c0268053234d21160c1838503a6043c11d823d2796285c44e87650df21a7c4f1824312d51d8e02c84f70ec306f42eec1f1022d175611d87970a7f4f1c50944b18476060c0e9866d07de12c43cb86dd142512c60c1823b03a625141208917009a075c02987a711160164501804b027e0b841c2866b046208f4336914510920f6c44987ef101606e488989d1096241bc50644b1a226090411d823d0cda199c11f852f0c1e05c488881fd013644bc25984b116220fec04b936f0a7e2cd42b885188af7015c156935b0379060e33383e9047a060c4e587810f061b84477874f0ce90d9e0258456830708ec11e897d075625141c3818313920d3411e8241121a08c433683ef0dba271c15784f9208608f41f7866d0dba1a0c4e341838eba19ac33083ed07c6060c3c8873f0d2a1b843ad4183847608f44be8945021e08fc3928723134206bc0bd8785169d043e330823b047a0f8c11f87450f220d9c3928723035e043c2bd89450306074c4e289a103122d220c1c23b047e06bc4f68a1103062d222bdc23b047e199c1f487450f020904118823d0cda0fbc4fc8921156226b44ab8aa914ee1e4c30a83910b5618d419f83af0dba2ab415784f9109d043e3a2866107c61e4438d866707d21e0411d8231047e17542f185dd079a23249408793021e0754497926113ee16ac44f88970af5043e3c9823b047e06bc1208231047a25c4484899d135605ec19f83af0b5615ec5a6889b112a1d8c3fa88451096043c0dd43cd847608f43b043678cce0fa43a28781047608f41b383cd0ec307840ed874713050f363a2866107c61e4438d8241047a26c41e68761125e075448484f909de26bc9eac6c3134d1d8646485b7069a199c1f487450f024a043c985dd0baa0904118823d0cda0fbc45388c70dba1ccc3b0884f27a6075448482af135d4f4e120823b12220abc4fd43cd8cce0fa43a287812502232433083e30f221c6c9e983cc936308ec11e89fd03aa26c2940c23b047a4a029e9c241047a24bc0ea83b11212264427c86c5135d24be120823b122213e427789fb0d8627ca464c23b047a08fc49781d5127d0f361e583c9079a17742ea823b046208f433683ef0b6e229c46388b50dba1ccc3af86d313f607544d743678e8a19841f187910e36199c1f48781048208ec118866d07de08fc36e93d106ce27e44908ab112ae2abc556879307220d342db82af09f223243e887f5228a086410a93cfa20207c40dc4367848208ec118836706d625140e98a15142e245c9e78a12a7a30904118823d047e))) (q (q (ReplayFast.packedGroup 6 0x1b148088a08842b08c40f98385108e07e43cc88b10f5a090411d8b5503a6245c087869b047a044c05180a512d6274435a8817138d07e6120823b16aa07cc0e98917070a043c34d823d09ea13e44e889c70d6a25ac05192a483e7043c47a81f3274a28420f9c23f12ae183c4ce85b70f2a0e340f98241124208ec4fc8b550462087455682af09f207e410c821507620ebc2d08a33112625ea10ec23b13f223cc307899d0f2a0e3410e81f304822484087869b046208f413691450b62238451680a3161e033c35889e90c2a1da2136c24112420a8c136460f8cd60fb43a1810f11ea21121c6c23f12ae0cfc1a6897b06ab17544ce421d847e255c33586f5043a0cfc1a6897b06aa267210ec10f07d2199c37a821d15621dfc348823f12ae23d4335838d027605045508565079f1bb433a438d848224841c68a2d055207cc11f895704620f3c32b86510b6e44444ce880b13920f6a1e7c24112420e3451680a3055208fc4ab8b550cd608ec11e866d11662a341e786530c26183c87989d11542012c83743cf8482248411f8957071a28b405182a90dea07cc11d89f916aa19ac118911121ba201c40580570fde28740dc92a7042a26743ca83da843b0904490838d145a028c154823f12ae08ec4fc8b550c2a0f3c4ce85b7069a087409d88ab042a201210ec3cf133a1bdc550823f12ae0d3410e824112420e3451680a305521bd40f98b55021e1a6c33586670ad6102c1408a8d103a20821e7c6f50cd60fb43a1421d8dea19ac1f68a91079e090449084f5071a28b405182a90dea07cc11f8957047627e45aa866b0cce1bdc2db834d1542087409d856b07f6423210ec6150f2622ac10e88b8871b1bd412089210cd60fb41c689e90b620ab450e8743133a1be41218a448b630e344f48241124208ec4fc810f0b622ab435a8a9109ea02943e687ad0226037c070889a8f9b0904490810f071a27a42d88aad0d6a2a4405286a903e608fc4ab866b07da0fa43338809222643dc09d8141148a0c0455085650de2492a2d8c7930482248411f8957047627e45aa866b07da08c43e683cf8e8626721c6c1f30482248411f8957021e0fa433386b30d5a1adc3bf8aad15220294309838d101207f409d83cf027e29121e7c8f507da0fa482d8300871b090449084f9055e043c34d81f791621b4a0f9cb55021e0f3c1e8838d03ee0e240f98391145a291455886b3155a22a4120892109f208fc4ab866b21e616c42db8aa10e1a2672454ca2d148a0904490823f1152255a36bc2af09f21b5a5a6c23d048224344d68b55021e0aa4157898d0d66271a465c4f9119643225a1cb43021e4e9411e88ed91da28425a1c10f274a2d5411d823d03b607844758a10942705145a149c7847608f44e381d3142521165018844942319841f1879114071a3c0b5499d96aa267455749e996aa08ec11e9284939740743e980049357074c4cd499d847608f49e6497b96aa08ec11e8a7713d207544ce4969847608fc00481aa919b1a448b348978dd21634296489189b64e3240bc2af0da51d3e15784f911991c1e2db918e8dab1a4c04a849f08ed1a7e1fb8674821f043c5aa468d8cda199c1fb83f3095915ee2ea87128a7f136c9b9429395de10fc5af41d9a5ba118a0c1c09326e5043e149823d030607640f082410476076c48293c712fe13e43cb88eb04620fa4333853f021e224445a88a70c0e180c4c189790f021e0c3a78704821f060c0ec81e103b614fc149823d048208ec48293c712fe13e43cb810f0cd60fb411883e90cce15ec38d87850f022efc4c18607070e1a7c426889f12d6235c3d587650dea1d0c4c0868d254625a4121896e8af708f411d866b07da1d0434189808a7f08f411d823f125616ac2db897b0af62602149c23d030607640ed81e1047623ac1f4866705260e1c1c0898312de1c1c3c1429383b2060c0f081db047608f431789770d9a25b41d4823f125618b44bd857b13020d341208905278e25fc27c82af04621a0c82141d9848208ec33683ef0526244444b866d07de1b7411d82930a7e060c46481d9136216dc11e89710c1208c440b88a7116a27ec9e986830da91d863fa87d10ec1205e0c181d9136208ec14988f10cc20f8c31685db0c5e27dc4f986c313f61b244d388170f221ca63948674902f1e1440b49a7847610a426989f10d162eba40bc66b0cc20fa433385990b3e1bb409a875b102e14aa0ecc53f04760a4c0c189a71396076431689aa8a7f08ec149866d07de1e5c29f49cb84760a4c0c188c90b5626ae2bd89f6934f08ec12089110cda0fbc44bc4f90a7d07660c1823b047a0a4c4b88609046219b41f788a7109a196446f9045111a1f443fa81d90a7f1b744fd41d9830608ec11e829312e20764304824112222324087866b07da0abc29f870f8dea1d0a29fc23b0482244411e897107d2199c9ab89ff0f061c2438589f513ba0d141c48763112d0a4e11e818303aa19b41f782930dba26ba149c53f047a060c0ea88c9021e19ac1f6823b047e1c3c14989b10baa15ec4ce81af02f62d3c413c7850e810a4e120823d03aa24244c880df09f20abc3cb8631119208c42db89a7114e209c45a82930cf61b524d3c23d07d2199c30389b3134e1e02387c53f0e1e060a4d3c74f13951c3e120823d03aa242427c87970c62232411886cb0d9a269c07089cb0e1e) (ReplayFast.packedGroup 6 0x2842071c23d021e015c9d288ec80af08f40518b5501c60754464810d0c0a180c4d48219021e2d54051810d01c6075411e8605134a180c4d482411212015c4d784f9055e042c464834d0b6e1a6c10d8213037607dc3f84219847a08644d2421b848208f448484f9055e0d342db866b0cce04543e587cf0fde22d40de90c902761a2c2b5840b13450866120823d121219ac336804b00b241bc4d1410d848208f40518b5501c607544848057135e18c408588c90b6e1e54087869b04621a0c4654057848208f40518b5501c607544848631021623241a685b70f2a043c34d8231021a015c4c282190cb2228445387d110ea237c10e898b0552086c4d286b1071e213c1d886c513210876086823d0d361acc94088990486265a10dc241047a2424335866d0552029c08b848d009601641fd8459134508660518b5501c6075411e82410432242202bc10f16aa028c0ea810d048208f44848631021623241a685b70f2a08c402b821989de4f52086c23d0c0e181494086b11349015e02b82ad021a07e632c87d10229038e11d82411222038c9e982a30d8a2752071c0a3047608f44b8860902162d54464834d0b6e1e5408781f9047608f44b88241122219ac118866d043227ec361892f0d8a27cc425865913aa21e43e887f50ec2038c26387630096106422b89f084331a6c118874e83f308ec5aa80a31192042c087869b0c9e176c317862d13e627dc36189fb047608f44b8824112220d342db866b0cda269c40b88b5116e20743b0836713e1042e0518b550cd60fb411d810b03aa076c4fe874302162d5405181db03aa08ec4fe810f047623c4422410b81462d5433583ed02162d0c3a1413d8b2e10ba085c23b047a26c40f089808147043c33583ed047a028c477810b133a1d0c088ca030e81042e08780a302222d5411e89ad0482243415789c702162d344f482a9131a1ad44dc861109ea1aa41568989054626541e983d9047625f411f893911de1a6c11883e30b6e04f40dd817902f6085c4d088a70662237c44c899b059e19d209ec0a302222d344f4823d04822434154898d021e2d544d682af138e1ad44dc861109ea0f441ec823b12fa1a6c11887ed0fde235c44f87670c6e07e44dd410d8426086c87181ba821708f4120890d055a26241518995055226341f683ef00960434085827b05160a7457e4111847608f4051897d0482243408880df01c2265436689ba822304f411e80a311de043c1f4866702221d140f9ca110efd044611e80a3135a08fc49c8241121a044402b898903e60e0c1c0898d0486266a0f9c23f047a028c49c813d048224340888057131207cc4ce834d0f2a26b411d897d075623bc087823110921eac466823f047a028c49c898903e626741a685b707d2199c3bf86f520ae085633b873683e708fc11e80a31272043c33592a7274a1c2c384899b138605c45094111827a044411e80a3135a08ec4be83ab04822434087866b07da08c408a87cf042a08644ce873f03e6448c9d2899b15ce0e041ed4219847a0904051890d022204543e7813d135a08ec4be83ab047e24e4087866b0cc20fb411883e30f2a0d342d083db02f205ec0be8383070226844e2898d13360cd42cd86ad059e492a10ac23d0482028c4868111022a1f3c11d897d047e24e410a899d0b4205ec0be89a10e5a271210ac13d047a028c4d6823b12fa0eac477810f046207cc10a83db0706263435687210ce9085611e80a311de043c4668ae683e708fc11e80a312720cfc2ea89a0827b08f411d80a312fa090448681f3137604f406f86cd132904f6051823d03e626ec4f4813d0c1a270c11d8b550c22274432689ad070e1e4c088897d075608fc49c8241121a08c48c489a10baa26741a6879907b61eb44088115044a012c02c817d136a2714214845083e708f405189e9027a18344e1823b16aa18444e8864d135a0e1c3c9811112fa0eac11f89390482243411880e1231226842ea899d069a1e643d6887d022a044c0258059013626d4851845108b61064261413d847a028c4d689e9070e1e4c088823b12fa0eac11f89390482243411881f303f226ec070863723121c1c09e41f98e8a19841f1823d16aa028c3c8871b11de19ac1f686c30d9205ac3a193d083e708f405189ad070e1e4c11d897d075608fc49c810f0d3608c43b388e1228a0cfc1a6813d86aa2682088c23d014626b4120890d16aa13e427789c70d8626ea051cb55021e1a6c120823b03e625140e98917042a08640fc83c906d60ea41a4899d0b6e028c4f493cb113a236c46e88e10fde1eb410e81bd0ec206ec0f8813d09de1f14088421d96aa07cc0e9823b0482245c4a28215043207e41d489db074e08744f640a396aa07cc4a281d3042a08640fc8349133a16dc11d823d0752276c1d389ed0482245c1c2810f0d3608c436289c709f2028c4b586b7140e0294309826d116a1f3c43b88a70226122c25f86cd141109b6120823b122e13e440b40a389f2028c13f88210f9e045c10ec04b00ae42bc4e74219848208ec5aa81f303a6245c087823d0f2e1e4c4e38a170d621acc50380cf014a2b8a10ac24104762d540f981d3122e0a8c15789db0d8a271a0fcc23b16aa07cc0e9894503f20cfc1a6835513d907e60f9838504621e6442388b103f208545aa81f303a608ec1208917021e1a6c36989c70d86)) (q (ReplayFast.packedGroup 6 0x410e33c8f48a023408c28c5009a31620aa803c36d20fd393602193b49b170c9493d4b4d9b1604bc5a64d8b9b1604cc6ea4e1d84f20bdc1254dd39bea04b473a4daf8cf235be6e0812d1c75358609d81389a5319e474d4ceb99d63842690cd9b025a384a678c303032933ae0968d989817392c0968dd0977f38740968da2977736bc0968e28975f374c0968e4c96e704b46e04b4f981604b45fa4b4d825a393a5a1c185204d2b9e4419027210e07740ca4ae3865e098a548c6791f212a369cf888b0a2d291633c8eb29467011c2b88822945b10dc29a88b19162101a50ec6791ed9284e29a870a942319e472b470b8bc202443854a098a721c2a503c0910bc220749ce49f7a5a605424f8c571229d271e4e3807a8f7700f40238c06856b0ad41f84061807206d421f836b0f76018208cc00d023127a614e900893bb0dac01c91868233046480480ff13b70f0411549d5864a4bc24e8c047110e4c924e7d1ed10ad272629b8cec938f071c0e585c900fd27162dc8562937735dc33b8d7a9373024468449b5a29a22224d8cd6d0cee35c24d6d1dd080d202633f88089357163c21749a9812a124c33784c908e9269e23e9132918b11e423a863911892696268849293470d642df9058933b11f48d340c9847a0904064499783de07aa24ec39d073612741f3839d073604a406449958bbe4de2105c20b01a112ae01584ab040308040684991a2a6499a069c0d30591263621b91a693170cac4c4c29b04c9127606885070191124e249849c930b13449a0497f84ca45bc1304799a55e03323b0c7610f3125f61d9896a92f725ec4be896f03b6278a4bec1e1135525ee4cb8a4503aa2772225c44b085d25de93a82c892eb0c64972826292db41a41b9896b876a09924a2c65b0cba15aa497c63f045124861e0822e922f133436c932e921308fc11e816c91eb351c33b8d4a91e734dc478c6771a7923be15a812891db217420448eb9a86233633c8d469197232c6b086771abd232e33e86791ae922e633c843717c5224e09b8892916f10cc99d48b584021582459c5e108c522c642c9029264922a633c8d36913b33a433c8cec913704bc449c32505b521463af903e9093008420ec88b10ba145420e8406908f04dc16d48458c2e187c23b4823903a222c46c481d81221e9a40bc5e124cd2046408867f0cee348a408cd29101319ec6ba48078cf634da402c43302791d1e2f08091202915a644393468acf15a433185668e031d1c380449d893a19ba3e8c5f900ad1f361b685e320591e66675853b1add1d8e2df842a8ec314d429b8cf08e431734390474f89a611d4396d30b08f11c9e26993c08e4311ec23b470d88f610cc8d347098e123482385c8870a2d1c2633c8d228e0f08dc38346d784721b5a382c3f724551b4e04a93c28d870fcc98646b387e64462358c44325b51ab601592888d57445c23a421d89f6087210dc6e304351aa61a892d68caf125c9c44653825a43ea328c01722b5188634993b08c2700cc2af90968c1f1bc492142d180120b42304c5b720ad181604b936e8bff04d493745fd812a4e4a2edc69925711756099926c8b7b1a6494645b18dca4aca2d0c6f12419131e30a885086630eec19840c78742031a25fc5c30e1910a604b937087b30f149cb43d18b8e4a9a1e6c3f326210f262de8726878f143494b43a9826e4b121c7c36125250e361dc9312870f189494d43858b9248821c1c6f1200d0e0637891c486d7006c21f840686cf1404093435587460d263108780867f0fd433a426d85fa093210ec4fd0825086e2a785290433002484b41f78bfe196c2fe41f3852e0992087c32f04c90436372871482170ac414f40e3846e0d1442340a3805a0a2c1274057847608f4087869b16aa028c02b81db03c2042c071864d0c9e18bc4bb810d13060e1c3b388dd116208f4120823b120a1b0c40b897e821b08ec11e8b550146015c0f081db021e23ac46683e90cce07ca085c23b047a076c0f088eb07d2199c3a281f30799038e11d823d16aa042c051805703b608fc0f0892b0b6e09044828795021e1a6c118810d078e0ea44b681f701c6260c3b388df114e13e4362897e81c7043c085879516aa028c02b81db03c208ec11f823d125616dc08683c703ee086c41183cb0482241434d823101c62284458821d12ea09b410c896a84db029c13f421d81c61a6c11d823d043907de11d823d11d60fa433386070c0a180c4c1897512f21aac46687050efd043611d823d16aa042c051805703b608fc0f0892b0b6e09044828795021e1a6c08688b703ee25ac1c182a90436194c3038605130625d410ec6b10da625fa10dc8e10d3608ec118823d0cb21d9c071898283ef08f4120823b120a08c40fb865909ea13e44ba86b512fd07de11d823d043504360858b550146015c0ed823b047e08f40f0892b069a09044828795021e08c40fb896b021a086e303860513061adc4ba410d96aa08f411d80a300ae0784118810b0f2a076c1208905047e24ac1a681f712d616dc087869b021a260c10cc6b30e9e25fa0fbc38305524512086c10b16aa028c02b81db047608fc11e81e112560d342db8241120a1e54087869b04620e1c3b3914511be0abc15488a712fe25ac27a86b512e9038e11e82410476241427a84f912ea1ac44bf405781462d54087823b00ae4e9407181d511e2) (ReplayFast.packedGroup 6 0x36d425a8ce30bca0db410987a083b735c40ed4c1b801a1d3c269935a97c300e497141db97c2076c010869b001200341fd867b1d0a3aac137827309fe3d8423e901d232644cc68880371835464e0478d34a03b138414e932f25e13f8623e93fc9d57094412792ed04c609849a882b1051a0eec9c182829d4f1c5c388835b25592f865f08d7183b600341fd867b0e9e1a5c9b78b6c934b1a644d24d01806e4ed25f0cea703b6008433d86771ec211f404891331d5604cc7f0934117c240746804be181222f8401f8d709fc304cc04881db004238945f08f1e9d574fdc7d54ea783b60b0c09d81390cf619dc75393f71ee53a9e7868fe116af503c0879419251e192491141db826e008400681db285a2d5c753874f8d2e1d3a753c1371d4e464c33b8eaaa85b14840ed942b0cee04dc7a0542b826e4fdc79b41db83b6148634b8520a84700e40da843f2179148600886750a424f820edd42303b6509aa14c6771c2d509e33b8ea0a8470084a1191938b1a11f48c9808f228626e2a11ce9703b7508c0ed517b8cee39020edc1350cee00847b4847d0122076c8bd9132a84b11f4048919292ef0db44bb542380221ba433a858d28431b24444541f802242729fbc47d283d362e3ae8d8a879f1a641e74d8b85c21c5a5f0c47d27ee011401f8ee51b164d045f0517b801239045c88f8527ee011461f8eed20c645eaa0fc02102760244a0f9192a2f7493491c82b122f5507e2cb858d027150760968dbaa83720a4451917c9b271784048847d139d35f66c98133025e35f2a0cd28f281e03ec08752ff8b2e450a80ec0371c9238947388d8b180d214e33d92c48fe3008429b93c1096a4f420facf730cee3db20edc2e50a760084048847d10a647444e7885d03b64bfa028c0210a760b94164883110521f6c42d8051114640740a88153080e102437f81f50b6a13c43f84727804214dc39347f1869a06ec24588750fe1505e9308f6ca82b3b9409a8e1aa81f0cbc2cb940f0279504e81884049c4736a40968e22a82319ec6f3540f84c60e140d74b45801a2d143a7540d80824ed2a05c0210a6e26b2a04c67b1ccd501e1829176a80b19dc7a054038cf63db2a00c12107e14ffe18291cea7fb006c9fb53fb8cee36ca9fccef50cee3bda9fbc43f0072469a429c0210a760b9442991d0a7eb17944fc53f38cee3dca9f8c47b24bd48ae23f922aa7df19ec7d353ed8b1a450a9f5c53b1b7d4fa60468e94a7cf024479b53e58cf63d5a9f1c091134d4f862698888a7bf137c267866ea7bb164c26f8888a7b710cc8a8539fa73e3b3a9ecc47f0811438e87182ca939f273c20453d78cf63dda0bfc2e502fd49a69349242a7a717849e953d58bc202443d393d3911621c44c8c8d90ada26429e8c5e124d24e3a0bfc15102fe0b1a9e7c7a713594f362c993cb89ba22229e4c10703de032a9cec53527394f1e73e93c58cf63a6a922d3411a11144e289845ea3c7023c8f15057801248e48b1827320ad10069228400a787003439653b188fa46aa08cd14309c2164c08c51ad88fa46b24d4c12f1b2126964d285f10bd626a292fc03f24bd45d613e91749d174d04745539f8cf63a2a9cec4e127814e5e8a184e1053a4bc48a592a100ee10b29c9c1ed03120b2a9c4c7fd03d946b6459915110ce10cc8d65379887e29329abd3571ec5415e131829b06360a0c82b49a588f2269423b537380722f8a9b8c6771eb91c8642d902b0e421022396c4290e594dbe00684d30e9e4d6e33692cd265926b6445885d13591c863908516a6af19ec7715341801a450c14e92f109c24a7c0825333807e4ed2992c36d1ebd4c4e0ef8518a623160c217530d8b06112a396d33309aa1cb2807c64b0455382604885e1201d22ce04888b29b2738246c94fc18cee3f02985c5390a2d4b9623e92dd804214ec8e04e4f88fa414a723ce4f026a3ea26e6ce47025a3732704c12d1c113e3675281331c15395672a81331f194b6e11988a69d4f04dc75352d785ca034a969c84b10f21312925d2d3026a492a969ce3902623602962d2c5026a04b46d552c59c4a04c46bf52b99b7a04b471b52b38cf23a1a957c6791c4d4a6e7039297825a3642702ce05025a363a949ce3f026a3dc2946ce33026a3d1a944cdc5025a38fa93ad2751e8d4a162b888d8a503363c0988e84a4eb04c46dc52718fde06f2737c235046e052a6f3cde7025a399a706cd97025a38326f8cdf1026204b47374df19be204d46c4526f8cf23dda765cecb026a384a936c67924cf37040988f6ca4c304d471d524b825a36fa829c0910bc2414c921c53524d548ae80e93230811488633c8f0ea41b1a046d451ed8cf23d8a8eec535083d323e33c8e3a98fb31f4647812d190531f609a813118f94716324822aa31f14dc20f87a71091462e29a9324a3133a440998e06a2df121c04491c0a2cf02243d34d879ba204cc6c351658fa620a220fc425083e4cf288ec01f003a36e2040c07b223a0202880c5372201456e29b85351bf5453629b85351be9448e15d86dca2330b0c0bc8138a22f19e465a51138a724c92888c4872629440629a8dc4a1ef021c8d350f38f8603a2871c1ed0ffe20c286ec6791e75432633c8fa683af075c3d349778a7625da857c63d0bf142363408e7ca0df09ec12550579c3a45fc17d83f092ef0b944bb48439086231a822c6791b81)))) (q (q (q (ReplayFast.packedGroup 6 0x3f9e29b86a51f57177c25a91a29ce33eac0998e709f4b121c2024fa39c723b947b98f3f825a2d5a755c011001a096c3a784d302661a945cb4e8d9dba39ae33f8f409b0f3a8433f8e7c9817302c0978d869ccf399c099812f1b01399e718812d1b6d2d065a08f369ca33a640988d909c5713544444e17a6260c320edc08d007e084c0ed879e9bdb3dac3708f669b9b36c40968e2a9aff390c0968dc8900b0044006825b025a20126b8c5e31a2b0db45fcc08d007e084c9c4879e97eb14d468a4bbf977e04cc0978d8c977f375c0968e5096532efc099812f1afd2b1e70d812d1b412b1673b812d1bed2b0e6f6812d1cd51c9e6d9812d1c590da670b812d1b39076e3f2819482a70da40ed872702a52b0630f87358c464a2a0a9c1db0a1e054c1b484010e69256e33b8eec91ab1a6423c48439b5a04b47134735802200343a7825b025a2ca2289c6650cbe140c2fc847288030fec60d436982a6076c1b488d517ea1004289929a8d072fe40968be88a27002453b847d0d3600341fd853721be215c42c886b2052144c2eb8eab04de42d42b693ab085e106427f931d0cc6168c9a285c70b9212b45618ac112b61c74341834d0afa210c39a440183b6054c46a85e11c12219c805847d10da40a4200852f21be22b4727800917ea29dc1b4850f0d3600341fd8eab04de13fc8a888d9086615b486693ab263a2d3c331865d0b8e0d9425685f7158e2b145f84bf583b6054c46a8e7d08fa00242f08e4f1c12219c436900b115a40a486f84010a5e2fd46d048d586d23b8c74b92b900420fec00680090d363aac13784ff14ee502c61a901d1a0234ca412c2e10f990da6004882511aa373453b8d7105860da43534d719b9a35c40048a7708fa3a6c60993fd011e49126b8c00914ee11f40bc850f0bc2393c7048d710272219c436900b115a40a4200852f22a20d9461e4dcd88fa00246e68e7d08fa05e428780090bc2393c704813910ce21b480588ad205210042978bf5a2a20d947754369825e11f400485e11c9e3824433886d201622b481484010a5e0da45fa91ef229937360978d8f0122393c70491ab1b62219c29788ad06d1364e9fd8dac9b0b3a1c33b8e8c91ab209477188d5168304bc6de48d59d2e3cdc0048a7711aa4d040048a77168214d461a8d331ece006c0468213222a1e7c7b587fd0bc60db40f64b73803627725a0cc351ec634cc00d808d13b929de96682b0904b1a6c004800d07f6209423e8a771d5609bc27f847d0a6e437c42b886b10b240a428985df002240748d590b5011e15cc69e909d1a7d29de29b86a5235613844d4c08f1a35209629b869b001200341fd8ee31d56099c139882491ab00fc01c934117bd21a61418252904b3d8c61a80618042018240ac6952151054e0ed81530d2e143c008800d0cea1c9c40a84d31fcd2056008800d0dce096c096867f100b00345a0874e8d4b008429b93c084b7134c34b874f111219d446286610cd6494a0a9c25b02a6076c35285318cf633aa0a9c25b03b6054c402847d0122393c70491512356219c33d88ad16e614bc004853106ca39d2402c15328211a8e6e68133025e36120a9c0210a6e364c0a986a30a6e008433d867f1cce04cc7d18fa5027a22dc9a346a382a6008429b8d930cfe00440eb8133213a3e8a0ebd09d1cd5054e01085372782364c09d850f0586502c09c940d02a609649a388810cfe402c0eb8805080d09662708d6a82a7008429b8d9302a5075e2708d6882a7502c41987dd0a6e0084008867f0d460b948b682c902a609640eb425b84b64f12353c9a91d211a96352847d0a6e437c42b885910d640a428985df0cfe3a8ca0f8ea08d4b19ec76146a38d2a19d485486e71fdd096e0ed829108fa29dc0488e4f1c1245448d5886910ce21b433d9087102a22b4417825a8a6314bc2878009027245341b4c2f3272a45d4129425b8a6214bc01080091b8204bc1b28f3f060a0b2c1b6825a86cb0bfc869825104fa1a9c3ae87170e321b7c90142a5a66634ca148c67b1ec5096e022830505960b1c1b2836905c20944129826704fa096c35186a50d4e0a943b288d511ae209407193a90521416e33f8f689fe7007c8b74fe7918a22227cec5e508c53c9e0d28262866f19fc7f941db866e076c7b64d758e2a0d561aa87128edb1c54389876d0ac529de02293e28a431a6482d42b1a5e648e4139924d04c6094415883bb26a20fc228fc03b22650cde19b81db24cd0cde29081db1d3604dc09a81db066e392c28f83370042076c09b8f9d1aea11f404891330cfe00fc77a93411a8d147ea15833783b64984010813703b61a6c0088009001a0fec9718d7506123c9c1bd867f066e3aac9a082731ec611f40489133007e4dca19bc135026e0cdc7878f29284a17941b6851f14ed3c9e37690489aeb3f9c23e8091226600fc0228d7526823c9a971c13727ee3d8a940c2e5260d47fe281932c9fc307b40c282ca8f434d448ff41db83b61e8494083fb18364a0434d8009001a0fec9a08eab04e63d8492591931fc230da940c67b1dc91e860ed83fb0f42306c098800d0cf62ca43a747a18262076c3d08677250234446ce5281826a04c434d8009001a0fec75582731a222fdc6f68d8d1ae3006c01c93e29a231ba42c69421067d1e8609b8131002219ec33b92811b4636a49628db30b1a427444494252286) (ReplayFast.packedGroup 6 0x2453b8b4f16b620945b2c0911ec12d6e1b68f74969f00e461b48258f4620c416482e1269a3d84659847f226512ae08c81531edd0c4e08c8e5082af17848d088b2823301440bc8011001a096c08c415598da2f5c04491be8233055c5b28119002219d4373805102f20b0c09c81f7104a0c4c001801f169e14d40aa8f6b095632c20aac2c306f64544829815508f60db45ad8cbc969f004433a86df1ef219ec5e14313969e004433a86df1ece02441898045002219d436f8bc3801229dc7754825802219d436f86e7104a000c00d8c3d186a0b0c1bd8c4106da0552412c0110cea1b7c4128b4f8a6a4f044d69333168a138469948259ece0b8c61e44ab904a4d320aac5350bc2490c8408aa111160554419895702f60b2a08ccb4f0956000c00f80110cea01440bc800d04b61b7c373817902a63dfc7b28f83196e14d42f0836d023242041098d3889572d3c025805102f20044006825b02a612ac7b24b4f802219d436f86e700a205e40a9800d04b62d3c00d8c3a969f054c5a78c6318ca315429a8091107d2d965b2868f00362f0c0a9800914ee3ddc33d8ee89787054c61d4b658d2e055ca0f868f16c92eee02293fe96cb01445b281531ec92d960a985e10122131c04885e127a620044198fe106da3e0a255c09102a612ac61d4b4f82a60b8c7b2480b8072474c3cf90c10a631fec417939285c7178404882e28957054c1898045001229dc77443138bc2131a0abc80b0036007c00180110a6201440bc82c3001a04e412d80110cea1b7c1898bbb02ae12ac5a74b5b8012003414580a300ee0332255d3cd261a0c4c00886750dce00345b28bc3096a13349828b5b0cde0a2c2554bc3a79a4c34004800d085a112414584ab019219ba5b2cb651da6415c33d8e8e969f002464d8a77169d2eee0048535184229dc9cf41578012003460c8bc723560a2c9a680d188f6055c0684b4f8cf6325a4dcc01b003e00240068bc305164d3497d849d0601202e008853100a205e4006825b1015214e1ae90589017202c4dc80110cea1b7c429480b802219d436f86e7101600fc5a78d191a1e2fd441f4b4f802219d437386df101601149ce80110cea1b7c74549b99d2e26d604789b890a713849e085351d3d202e40587a70fa23b6a41fcfab2781202e34187a71d8e1f4629a89ac8f9b11fc8d546838bbe131e3d384c68627054c0048313183d14c634781531d39131e860887122ad0c4e53b8ecd0cf63a22171c0392182474c2b689b480a30b0c0a9801100120034028801f0042006c1718c7d1be20a2c051934d25f60c4c0b584c7025a04f45f7830100ee4cd2263c009180e29dc4298e6c86270144010815305c61a3c6f842e3898e4a3c02887d1002219d437386df0006007c010801b05c60c4c096853109a60fec2b381f705860db42f1867b229a388a298c0110cea1b9c6bf44c786260144001801f0042006c00887d10cea1b9c36f82e3098e2eec010801f0cf632446e9934d0a6a2092263c0110cea1b9c721431380a2000c00f8021003600443e886750dce1b7c29882e38e361a0c5a7853505c6334c0968f3f1b690b8e1b685e30f9a4d1c84082e3110a222c3fd883303d60b2c1d78313107e202c263903e969f00246e68a77169d1a0e004868314ee38123e8c0510042054c3e88deb025a19ec3478df29bd71a3c5ddc1530cf639ca3e8c05100421f440a98e0f251e3cfc25a84d31775334e0048e2f14ee303a3e8c1530d1e3482028c15307f600443e8812d19a637ac33a86e70dbe159c74c8f7506da37bc22d93c324964a4c69a808d00a137be0fb836d05860dec9258f612526179429d8aa09bd7054c669868f1edd334e3e8813d08664a3c25a80111c4a19d437386df09a604b41fd856702a607dc6ff8e191bde0db42f18deb0a6e4e3c3e6888505c20b943fd886b205e44e49a68cd29bd7178c1b682c31c0637ac29a8e2386f62a82701cdb11b8937be6f793d11ed537be6f78db11c05386675192971c463a5a6ffd15b1c3238a49a387cd110a21ac6ff913905ca3fa2714cfed1b62400270ccec51db238646904e258d2e1f44a0f813d251e04b4712868f02a612d46e193d11ec93896347843302a63b646908ec51c4714dc70cc5df273137fe6ff91391bd1384e0088e0d8dce41b25a2d3db1b611f463e888b78cf638ea3e8c8b70fa22d147069415251e134c25a8e1327a23c3a709c12d1b5938363e888b71d0d36c629a933b24851f4679f8b4486ef0f8c33383e906ee1f425a2c8b71c7525de1728a60916f507c0088e0d116e2d14096928f027a12d42198e130cea1b7c6d88f21258a25dc78e4db1896a134c6d8853727a23c5c7898e1585ca1f326d8cdb51b5236c42f192689c27054c709868f1e35384e0a9869717772eec9e8868f1e212eee3478bba968b22dc706941f0586054c00881391c523894717813b0d1e05ac6e68535268e4f0444284b510d644e45a28e22916f22dc38d8fa2916f383479f8e0f058604e409d88b707f64dba45bc0110cea1b7c79f92b91c7e384c8a88535116d383e0a98e0e9c2738dc9218e3e992711fc6494e0f8d1e38f2706d41f1c2639f400886750dbe3cfc16183fb0012383c09c8e191c2a29dc09d85350d060dac42c90290a2e177c9b78e0c9fdf40c41b54e1382a600443388e1324923a22709c1531e7e19c400892491c25)) (q (ReplayFast.packedGroup 6 0x1f9c6948c6498fb19f47504c65854a1f9c74a4c5ba5924742405c6791e511f9e3f3880b119f19e47be441f883e1c2a405c7e7054a3d7a3f3c8cf10161f9c86e4c558d2e05aa467c36d0bc6233c62a8daf10153156405836d0bc615c489a48cfa71e2214467874a98173e049a68cba93ab19e47734849803e459a405c7e7054a3cd415287e713aa21242f18c0b18b60a9400880091b7604b453b8e3518662dc400d880b1eba024462a816a98b70a940048f5b0a6a29dc9a38f571fde30ca605c2a50fce27544248c5b18ca04b46d38c0b0bc60a940088a030dbe378c33a86971bc2382423e886d1842055a632c2a513aa178c15280111dc238d45b883051eba0b2c50186df10623d6433a886f1c12315262dc2a5283a0a947ad8ee11c6a14d41829025268d315e9f28ee098ab1a5c7a94c218a5e2efa605c67f1bc92efe41788d10592362c3a44b7186124df2424c5e3054a002429b938f1102402c424836b0cf630cc53b8ee093ab0db479a4849854a3d5a3f3c2c30fce1a9c4ea87e7025e212433e86810cf22dc42b88dbd1b8e36848a78325097a4bc46724b718586302a5a0c6cb04c927563f3812f0022212433e89911b8d21263f3812f054a36ea3f3c8490fce34a24c8c6eb24f921263f387f1854a3a523f3c53700421f9c3f8867d0d02212420f8e4d0e1634cc77189d51ed11fc63f38537004219f44248e4d0022003434b8b710cea136c3758d3c8fcf04cc3f882a50fce14dc010938f1102402c2049029111638d4999899093d31a3c35f49918a6e00841528f531a6202449e8870b08fe469425a8045195e30cc4f48ee08fe314dc010812f02660a94008800d0a1e0fec34b8b710cea135c26d86eb0dca08a42ce85671c6a1fc47ee8d630ae6084c50547f1a68e222c9998d308fcf178c2f08fcc8d4b178c7e642a58a1e0a92351c0450fce1e8a255c08f09550a964c887f10d4605e40288011001a096c5a080210d4a502c27082a493231fc402886a71d563a5a3f8cbbf0fe22644008812f02a6370c34786750dd6306e6e386771b812efe4c880510d4e008429b86a50022412c2708ea31a12023c41f481f8a6a20fa36ac81f0501082e36a849f0516082c9a64baf857a04a24c8c051001a264479b8b770e9d2d3681a851493231a8c0288f3b169a02440048991185e19ec53b8edc969b1a9c01086a528161384696803f1653023c3d349918bc2006c01c91d3103a21ac4458990922f13848a192f1053a4e5c21685bb122e1162351c011001a1a8c099825b1c6e01445948e668d4701443518b290d4a134c79b4b298d4a12d461046a380a21a8c59480510cf6302a351c05107f62d3460d86a2969b01445d78b4d025a3cfc6eb867718152d360048a771afa1a3c0088bff0036302c5a28677169a05ac5df4baf80a2054c5d78c550cee3eb40998e7298ab3ecc0998e78975f054c5d780110d4a12d462a84d30cea1bac6108f9e98ab2ebc34b8c211f3e04cc7344c21a7a246225d7cbaf026604bc6c44bef811e1e8a068c71325f22fba028c05101a207d2603c53b22f92fd633b8f1e97e719fc7b947e78ae61f9c8158e16978f15cc184879f21821f94417819503c2471a225c585089520560088814830b06148034bbd98ae4e5c6b54b718a6e008423a847908f617345e348058ed61c5a201c5351f09100661f8d3d003600dc9da89ac81a3100433f840101a201445de869327862014010867b08063b44a068d3c900b2014068440196e219dc2008ee6880714dc010800d111621749c785150b9a15b423b842f08f610cc2014401880203425b8c0d100a200342008b710e9d2ef60a9800d177a1d3a402c05110092fbe2e18740978f411c9c74ac59b8e04b472040d181a20144561c67f05c719ec7bd40d181a201441718f150cee3c3a171c2e301a201440a98d851dd23bb4184857311b240ac442883110d60b1c45982e108fe4d3465047278cf61c9a421c36d268e408c80c42e385c6034402886a510863da433f8ee2908712d49e88d868e4f19fc76842e380a203441718ac50cfe210a171c67b0cee1c9a068c0d115863d8c0048a771d360b8c61c4ac381a201445618bc38cee3da2561c00914ee19dc7508c3f05c7006c17149b98cee37f20ebc5f700ad034602880d10d4a12d40eb86771d364f447b141d79d424f447b440d180a235bc068812d0cee371a068c00900a20344008868f0cea0b0c0eb86f320c607dc09c837b21a6015c99f83bf85360da61df826483af03440048a77058644540eb812d268226e41b48ceb1bce2d146fa436986d219dc5618b451c010da633b836883af2ff400d81d719d6379c5a28e7483af2ff400d8011285238fc5a2867703ad03468b1800914ee13fc80e8bc302a61a9425a80d10cee3b349e88fe29787054c6908e3d025a2fcc6f48cef00362d9601b93d481a33b5c9e88fea80a301440bc82c31ac203425add4031dc927de4fb938e904b459416344ab8f4e502a189d16502a1034602881790022003412d80d08233199c2fc40d18232014418984ab0006007c00d88251c262d940bc82c3027200240068b5b1dca0c14165883110de3d847ba8cb30bca0a2c9a680d108c52d960048a77186d2d3e10981ec904b12ac00d811902a6002462d8a771fe219ec78d44ab82320c4c2558e1300a220947728b5b16ca2eea412ce1300a2) (ReplayFast.packedGroup 6 0x7c009809519690ac60468d36831703b4573818b012e0fdc6f78f7a83170fdc1528013206e00b40768dc1196a14dc04489d0830b03b433c80ed02ab1a0477340ed830a055400a801b0042000c076891717da062c61d8e4f1c1211f461e886722a246ac456852f06c9062e0c2818b02aa005400d872d07ea0a9400987dd0562245c8b18af300422fb435180a3269a09c417f82fb187a0fc429a867705364c84200491782aa005453b818a81db055400a801b030a062c39683f5054a004c3ee82b10d46000c61a8d33170609cc91c821304c60a3c18183bb01da19dc4158f69058e0c6c170828322fd0ac65c582b118711f761fd860501311cb60c283f502aa0054152818b0026006c00f809516120ac45e546a387ea40120c5c72d03161a8c0c283f502aa006c0108003054a3684611938b1ba6346c04a82131dc617841fa867727a63bb440081ed06da1d8684e8eee8e5b19ec0c5cee70d4606141fa8155002a0a94009809501260c140c281550042000c1528f631a6e37042f082130316438c29a836d1ef244547be46a382aa007c65a867b19410c3633d8cb48317084c00a80030a2e220c442888b210e1fec41993a903ce0b1c0d981ef05c205b20c2c155003630cc0aa8c57002a29da0bfc01f195d05560aa818b030a02448d6872d02fe1d8418681891f02379469c430d861a23c401f8bc70d450c367bd8de51a6d05fe396817f030a37341fd830d0ae60c2430281db1a7d1cb60bf81850f0a1cb23b0c17f07f61812396d1ad1b9a0fd41fd8f830c0a1a3c0b58d3f1f0e00fc5094605a03a452c48b8259857e13fa0c2c18503c72f0c7b141898dc21a4419f4185830a061e1fa909c830b06146b88f6a830b34cc0bf82c306f6143c0fb83f502f20a949ee8cd30456061c0c280850112004c0168cb0830f0fec5de8259009610b49968509203906162f1836d030a27e40c38189239d05fe9ab817f03c614c677686771dcd078e9ab81e302ff05fc1b685310f0a3bba298c17f06da02440228d7d103a1c2c17088710a5e14d4704867b1efa3de47bb86e71009062e603818b02fe0db412dc7851ebd062e0aa8f5282ff1784048817f10461e74298879e82ff1784048817f03da1fec41688850596062c46c417f830e2d0a0aac15502fe096c99983f7135a14d430286992152023401f8bc71f091816046803f178e35c47c4425b87f6143c152817911e60fdc396809709aa38ac34c8693085a16ec289859b08b2196c31c938b096611ca0bfcc0702ab096c6fe869702fe055499989ad0a6a35c41fb932b1f0d055634b82a507ee0fec28781790c0a1d840bf81548ec302140448013005a31b20bfc3f702d5055670183fb0a1e0a940bc860502fe001c04a8b191a7614d44d682b102a905fe1fb82a50a1e004c0188761135a27743ee88330f4e2f440bf8d3a9c070fec28782a502f2181469b4bd1804e2f42302c7e70e5a025c26a8e2b27ba334c34c842d0b0608ac289845900d618126fecdfd07ee34c46b8932b1ebd380629b80609bff1f640a64dfd84b6334c0bc8df1812e0a7426d900f0209096e12d8df11bfa37a477685730612076c4084de9885237a26fecdf104b63c1c33b8f089be3096c0f1c1e305c5349e33d8ffe84b737c462b83f7265605e4287825b0d2e05ac6938535192e222c9998d1a84b70fdc04b825a9be3315c1fb867b0d2e1cb46f7d32b1a6e35c47be4deb8b9a2fe26f4c0970e9d06162f190ff030a43026f3c67b1ef9379601f8bc69a4f3cbc6b88d2693e312f44f84de38cfa30fa351cf8514263da2186cf891b9a3da20f1c573008a1a8c5e38831238e0c340f190609bc302543a7430d808a0c340ee8bc699bb337433f8ca69ba70fd487d4dcd8bc202441b693d3100220cc7f0881c9afb0114a034c9789a6145c28a85cd0ada2a7e218938c8fe302247f088488fcf0fdc877472d812e1cb2152cd7d0fce0a9463e47e7854a1fc2390c76b20f1107e75481331c21082e004800d04150a9664b87211cce14dc01082a51b9a1f9c54f8133083e38da54fcc970e42399c29b8021054a373420f8f368fcf1f9c0088521192e1c841528dcd0e42325c733853700421f9c34c801120ea3d0479d856f086a4cf2505ca9f1382074c5054dcd9e6a04cc71a4d8b9ed219f47a947218fce1a543904d8784e6028a390c72100221f9c83a8d8b1b9a361c0108537083d373633e8f689b1700446c587e68e431f9c00886990e4241d46d34daf8cfa19e466b4da78cfa19e47bd4d8ba0ea0a94603cf5d0cee3d5a390c0110fce1a6483a8d870a6e00841528f5d1eae1c8445d8d8b180e3d6a6c5c7e70d3200448544c0785ca301a6c3c7e70d2a361a6c4c75308f1361e6c3867d192e1f9c00890751589361e1528c971afd3616732812d1bc935fea0e8e349afb004484e87e6992f1f9c34a8c9695cf011c2b88309178e2b9c0f181df2012471a573c0470ae22b9c28c4c97992e19e400887e720ea19f47bd4d61825e370268ccb7f056230ca64bc7e7054a325c29a88151eb5325e1528d611a323b840048f5d0ae61454440900b192d35ae33b8fda8e4300343904d61854a3464690c67f1eb934663f3801120e9343e11a8237029933be33e8e2c99d7094412982710505334e195829904c9325e53b8c3306d63d5a648c08b195d319611982370319316e2ef8c5a8fcf))) (q (q (ReplayFast.packedGroup 6 0xae415e824a82b706445a38303171a2dd405a8b8508d22cac0df82c7106220a481588a30a2a145c2b6815b171e15268be8b8882b704b40d58237046a08e42a488e702da05bc47c815b01de4c6a2a4c30316ea0b1c41488a30a9217345c68b530bc2178c5c08b930d321b9c3ad875d0c520e9498d91f9041a1e0c8e484a916f115261cb906888d308dc11a916d05ca0f2641887db029d07a65c786771711064605a8b85046e0c0c0c88b2b03d200040228b67004e0f245c683130a722dd468783250fa62e3c44092108793011c5be83f5007e2c5c11883c916f20a9423480128793111c209842d212e187c2aa93de83d331943ef87d303d2343c297853716f200a41e441e998ca1f7c3e98237046a00540108b7903d20b840a7852f0793425c22383b6832302d45c283030a9206441e44469810a003c11a8239000200fc58b87e727162e045838b5308fe178423187c1015506460c88b7908c300940f482f116a603b45ba4191876e021411b8233088e47640c887e3210e21ac44185150a5e4e8c23d842d096a11a42308b808a93009409782a516ea2de42a48b7d088e476411b82330322421c44185150a9b14bc20a4549846e08cc02387e105c207a21e4cdd3076f2df4091c679171102d605a812283d309445c4827302cb19ec5b34123a1b62d9c33d8b88823b05b40b98237047208cc47d81ab01620f2474583a5130102d608e8b7506060b840918b2b02ca02d45a38237046600043f040b587f208dc11a8239026a20940a7814b0a5e0054010801d16f22c1c8758415002602ec05c80b5049e071603c88f882cb2094737412382620b8408e8b7507f208d4119830316a6048c0b2815f038a17340f48ed903cd07a63fd882d058d07165a98b75046a08cc29585270dda4a7c1bd8b9306da25c2091c11d16ea2d4c09882e107f208dc11a82330606048c4958ed9253e0b1c41887ff03ca079c1b685cd235e2e4a091c11d16ea2d4c098813b07f20c0c0b4839d20d2048c2e6861d131e07141de929f0c7e08ac84c80950ca5071611b8235047208cc02588fb1db24e2c05881e7162e3ae43fc803f210e0632091cb53046e08cc29585270dda4a7c8418b92823b3b4c1788b531da60094378813707f20c0c1c08363023a14a4733817502e615b42e68397131e06fc9c58b4721162c5a08eced3076e0e041d98b53004a04dc11a8231047208cc18185510a9a154c5bc8b8d0246183c2b683c913020e643c181e90a9248bc7458905038a06fc1f88b47023a076c58b45498aa22de40f4813b026e0fe411b82390466012c9c58b170a92058447d80b103b63ae22a4c025046a08c411c823302da24140e2940083d3007c9a68b06824715445bc838106c60fe409b8b531db200943788237046a08cc2e681e90ff21fdc84387bd13062c5c76b812302da3b140df93a9168d048e2a48237046208e4119839702c20de447d81230bd13b161c08363004a04dc7624ed7826e1bc41fc8b531db215445bc8233046a0e041b181e90fee1ef44c18b17004a2c1c917801f1d8b05b40df8bf9168d260e01283f9046a08e49c58013160e025c00f80ab1d8a2e021dbc381004a1bc409b83f9253e0edc307852927164ad491781bf02d9260611a8233129205844b789830df226024a4c2370466252449e4ed396563b4c1708ed70fae1fec09b83f9046e08d41198b531db2079c2e6860f1cce4a7c847892b073a42ca76bc6f1026e08dc11a82311cde053c010852f16f214a43618e669da704dc1fc823504660e041b18b531db207943fb87d31dae42b430e8ed29db302240468b0727162c5a76bcb2b0de204dc1fc8ed7253e0edc294938b0a5e2c1c00e8d0e9daf2cac3788137046e08d411c82331256241484780730a5214bc68780211cd22de2769c6231ccd3a161a98e849d8b08c423f92bf16f13ae65958b470ca62bc2100c095019219bc24982009d6300340b683a11d150c4e29c82e5062645b2757c29522c1385629c8e149d570a6c99347e1858e1f840c64e8b82da05cc311820c9d131b9416e4e858b7e43b25a7c08d169d39b67368e850bc2178c7df4e859f8617947dc4e6d9d723ac42ef8eae9cd300d41284ceb99d63c8474285e51e19399e37881370a55399630c85fa9ca30bcc1264e29826644da712c57320c206526d5cdab1df63bfc29c8da49b5738948ef8daa9c4b14ec29b8f1c9c4716742cd85bb0859387607e91c50201211e37888469c33189c10642c18582049a70bd2d905b93846371852a82a306d400c81509c1f16140e781a89c0b1af435c83a32249380e371854f0a5137f630b85b90c7219ba5dfc36d177d2f865f090969bdf0e948554de5a2d61c526e6c08b08fe118a6c3d3a7216e11e26b8c8d920a222ca675cee30bbe3bba5f0c41725be14aa5e8c36d1ddd2f1e84b84130b724bba5e1c9d51dc12ef624c8412970714d49f54b4385fe0942573c085206d28ce00e922a942700b4675451389fa144a4eec01f22211b5e3cb86d6879f0fdc1e749d187ee4caa290c3f70a41245e00c8be08d871b0c87546ad82621ab2449c0311c391d8e37488928caf1a4c32b472d805243f2200c6e3236906162e4876281db03b433c8185031603b4200801b0e5a3d8c942888510d638243eecc391b0e3dda396c01f196910060c580ed14663d8a0c5c0ed0cf20fdc152818b002a) (ReplayFast.packedGroup 6 0x1b8c37085f881cf0fdc1f483e3002611b402b837906e61b84179857b05b502b6073800707de0fa405d8245051a1abc333866d07f612bc05683f70cc20f8c33a82631b121cac3c840ad848208ec073800701fe0f8c085804907d20fbc05d828d0d6a1adc34d86670cda0fec257866b07da11643a1842d26c602b2073c6670cda0fec05d84af07ee0fa41f1801308da03160738056815b0fb41f7827b018a02b2073c3790a420dca06ec01f234d03161f1810b018a2c54591826915d50316120823b01cd02b6120823b047a08fc512894b139a261c5148a271236286c3cb82af069a18541c884f907621c1c36b86310c6e288c2338a208093012423d80bb07d20fbc14680c5004e1adc35786670cda0fec257866b048208fc03e844f015a0a94862856300a24e545cb40ad87ee0fa41f1801308da015c91b8378809302ec333866d07f612bc056847b018a0122056c0850a7e4dd2024c66b0cce0fec2b58523259a09f411d866d07c601244248433080a469c42b87bf089e10a408588fd0a7624945828b15015a036c06e89d8924b10a40208afd015e07c458948fd96de01045924849804e1a36120823f00f90126966802707da09041f483ef07c608fc835804926da469a024c04100922c442148b348a47008400f8b00818b031482e802707f619ac120866d047e0bfc484807d054a04c42278051172d031601383fb0cd6090411e8667047e0314291813100f6158412181708a47090411e823f121205bc121852f232a020a062d2cd10ba0314152812d02622d745b68b0b1696011442440c5804e090411f8909048601ea05dc0bb07f60a2c9c188fd0d1a03142918924926f4d6402b492580260a945c3491d8cd608f4333823f121205bc17f85608a47004c29186749227006c0108aec91fb0fa41f1846b0d3223f2073c9d7124a24740738912924b090411d8924920b17341b18056920700f44c648ff91fe19843338901146e198433385f692030fa41f188e891ff19841f4866707c61bbc37885f511fb0de402b452387d20f8c09b852311d30dcc02b48e7a05621bc92748e59146457c9c8866e9147155c2ae866e91371bac16d486986be20b615b827a90531b948f44825888e09ea3ffc61f0ac91fde33284568fc700d4734825304de4b823f0c3cd0e811f5e2e1916a8f8307cc13283c107e11e0e3e981508eff17140d7473d806a39a496a82528dbb183c73385b90c82167a25fc6f1026e1b743b184bf05e64b9c1d446dd8e824ab42e185288d4b16fc2e285288aab1bac44d4549857a04aa286c2430e2d11361f083df0a121d043a18a030db90f2604a85fa869f0ef40d68228863b0e7c3bf431782c2441a160c36f256d0ad615a8ebb0d4a3f2a15ac2b51fa6179475e42b58bc2177c7604207840e009474541c587760ad20cdc50703360f9c093419b817e38620c8c3bd0c7e1874115912d0389053e28682c0823b1fdc3e98d0e816b065c00940a981522e6c59b853b176902a60548b310a722e7a054c5350a6e2cfa038c0b5170a06445a380a90a5e053c03881bf03362cac29b8b7907e600a484b8417086625cc313801301720822038c0b5170a06445a3811d015214bc0a78071004a0bfc0b94071816a2e140c88b47015214bc0a78237046a08c4595853716f200a484b8417089a0c5c1de81a700e224dc28889390c7e44aa038c627246202fc038807a862f08dc11a8239046624ac47d80c700ee093a0a7c237046a08e41198009025a0a940d0819716f224ac47d84170c4e02fc10440a983222d1c11b82350466053c054812d0342065c4a1892b0c460822054c027023a08dc11a823106060ae45ba80a905c20bfc16383c9165502a6013814f160e08d411c90db04a62d9c13e868116fa0fd40098085062e2cac00e8d0f01521efc3eb4317829e009c0c88b47037e3ac215cc6e505e6385a038c237047208cc03e88fb11ca01c49c5809516a608b45c0863f0bc224020a7c02703222d1c118814f06320ca41398283049d053e0a78b8f04ef19fc5b341c58342004a0a7c027023a06445a3823106060c9c197831d065a2dd45b3814f165604b40df82ff21a609440b6933f0506056e15b9224829f08dc11a823102b6343c0a7801d05c221a4583415b846e08d411882390fb620c416382e10d0209441298b7d04ee4cfc141813d244a01dc0e2411d804e2e340c88b47016a2e14118811d0a5e14e429a8b2b16f204b40df817302de0fcc1a7839d1712056c5c7832d07e209dc03d82b9049d056e0df8237047208cc38d873d0e62251c48181a70ca62594058898f0a22259a08ecb8d03222d1c08e8327171e0c5c0ad82e10a920bc45954549846e08d40a787db1176152218bc191168e02d411a8239046615540df819b0386241418b89148aab06445a3811d064e2e3c05a8b85046e08d411c823300fa23e447d88fd0b82069c311856111fe1cb42b78b7c82b706445a3811d016a056a234d3bb11090c5e311856482b704cc1908317064e08d411882330aaa0fc48b8878302b606fc0cd807312f239a42b3415b846e08d411983d9125504765c68191168e08dc119830316ea11a4595812d037e056c17087c111d2047481b47c183222d1c1818b8d16ea11a459581bf025a056c170816d0d5208c41de87e100f609dc3e047e182da08c42aa87c187e21e0e1d082528aab)) (q (ReplayFast.packedGroup 6 0x2ec04d81190d3e1cac120823b046208f41f783e3047e2494003800d012e2b9436e8b2103162c6c495892d02de0134588829f03e2242c49a8979136e264c0db81b5042e120c24282a303f124b633583e90cce08fc2b1856105ea3a2a026c72b009a19ac330823b047a08fc0b78b1103e224d44bc817b02fa267c4e083250b3524ae11e823f0a5e2c740b78b108dbb1a6402681d70be611c42f984d30f0a1b72492c1190d3e176c49285231641249634f81190d3211d4269869f0e5624942b88523163d249634f81190d3211dc2e680bb01121cac5bf8047218102ee584869f012a4d7405d491b85c2034a482c21303ca24144844907960a19ec5864857807e00e40228b15259a2baa1e4c039007e2baa1bac02106e904665bd81190cc2199c58489370792215a08cc119018924062f28bf882330464291c097265104665aa8b7b003e046439583e907c60de458c8deb00ad0dd682e8b0082330dd41b180570232198433383c926ca173439583ed07d20fbc1f185fb16f6025c5aa8b091632007c48481f120ba2cb208cc37520ba2dec42b836306ea04641c1890116d20c94330866700ae17ec291890716c61a5c9b5490786c604641c183250cc2199c02b85fb07020b849b285cd0e560fb41f483ef07c62cb458481f1120e10a458c8909807e084c90249078e56013433586610b3e2dfc1d480470a5e272a480c8570a460d8c02b86610cce17ec1b1805726ca1cac022879d0ff60d8c02b93650b9a1cac1f683e907de0f8c34b847509a6136c9b38b2d16122c640f8821303cd046602b8661023123f615291fc9193090411e809526d10dd6120823d018a0dd4584809526ba032a1bbc42916310dd61f483e306ea2ddc06280570b9a1cac120823b16f62e545aa801f06da2fe41bb8b188af7008c464857a91d3003c00580c8919301240644857805a02ea424c43308291cae0268b488e0f1b9c39746b787da09041f7823f26ee09ea35ac08b145514fe00e853e8d5f1ad402f45d581364d722bdc241047a008c06543278a6e4702026c04d0266175419386af16d114fe3cf87fd205d103600b87a68177090411e80c90176032a026c04d16ed075e1f483e30be623a2026c40d009a410409a823b047e075c0d4832f0e0d075e026813505860fb411d83e3047e075c0d5440d809a04d411d823f0356164435b4377812e4d521a6c4970825075e0d485910665050e206852a809b013416180ad86ee27441a6404d8586013420c866b0cc21664395812d03ae25a4056814309f32e1c1528b7a8287199c3358565083219b484b92cd08ad02b605682c3028502b61618377009a1064056872b05860ddc4e8823b047e0b0c1bb80ad03520cbc33086670bee015c1b1823f047606ac2b681a90606013442b86810a7e409a0ebc66b0cc20fb411d83e3047e166419981ae815b199c335812d0ac6013400486e1083219841f68241047619b411f844f00fa02b42cc8741035e1db4388830305c21dac163883110b6075c152891317622ecc98a89dd08f613e458541d78cfa2e8a026c2c3009a0ddc88a82c303ae15ec152804d02862e620ebc1d707ee0134161872d06ed1cae3358661047608fc8fa41d78e560c0c0eb472b847608fc0d441d783ae15ec11d823f26f62e94330866716b217dc2f0913d00ad075e02683f505860ddc39581d70e5b1a64854472b8586077e1f483e306e5050e47e8376809b15ec11e823f009a04b4395803302de242429782e1047608fc0d481ab060615b486c404d8af60b0c1f683e90602013459a81df07da09041f7823f054a2ccc3968e69028609ea0efd2730287212485040db806e4302026cb550cce19ac2b2857b058608ec1f483e3047e01341728bab01b604fc0a4894303a60dcc4aa40db85ca199c3358565058608f41f483e3047e077c49a814301b6173447440db847a08ec4bc82411216198433389c30a2e4d942fb888b08521e9c06d8b2483bf0fa41f683010cce19ac2b28661048208ec11e83ef047e14dc0a28ba111f224ac87584151cd220940ef89390bee119c214893301c22c920efc23f047a08ec49583e903c225b4464404d85860fa41f683010cce19ac2b28241047608f411f89010a6e14e45d08bab0e5a2bec00c891b125a241c4b7804d21d624940f081df01a52496330823d0cce266c9b285f708ce479c860491b8cc2090411d823d0cce08fc0a081f1127a2c3c0ea91030bee2542480c23b047a26644f081d503a640b22bdc57b174d1cae33586670ac208f411f803102dd15ee2bd88490e5523f688f869906990dde33083768af715ec5b64857847608fc0d481ab065e165c9b040ad93a202b20ebc6610cce075a193c23b047e0c9a424c23b047e3cfc2cb81aa8e572edc33b8bb08e0f2eb433b8ba88daf117486046b78cfa2e4235ac7b50f351abe33f8bb8864f0c9c0d440ad826a02b234fc0c50f0a18565c88677171515ee33d8bb0869b1984333834c8a7f2dac5b685e116a102b633083e90cce0f8c09980ac89f3090411e800d270d0d362fb8900848b002c33a40e7964a14ec58840c58cc2199c2fd8936815b0dcc0eb404987f60fa4336866707c602ec257804908ce0312024c049017609f423d8241047602b400680ff16322c248978af2815b0fa41f780bb051a1adc35786670cda0fec2578661015a039c00384790d3e) (q (ReplayFast.packedGroup 6 0x2a3c4ac8161039e072c037807900ea012c50f8923054e066c54986a100af029c02b419b8b4a2a8c2d5895902c2188c2d38a8f0b4615b447b819b0a06158c2b581830dc604d4009852d017217b485140c5872e0e8451786070f2617341f280c4833716942d38aa308162a3a062c64b13f608cc3238a990c862aac32e862b0f1a1d0455985a911fe446c22d80c50336248c07084ef25a523fe119809b017e248c15480e109de439a041c3a5073a0f940b081cb0ac615ac37188130e26020c3a048fd8c4e140c0c1840b095a12cc2f681ff0ac523a631385030306102c2b5856103fe17b425748e589f642c2464c74304f60adc86943b587260ed40a1423b84a6094416b896b047522ae37592488e9320bc81488d10592145c37e8748914713849509142912300d413082631cd2215e12787e38776127a3e0c1830b0e4f2a3d0d2350c4207641a6474fa0660fbc2fe473d8d2e12640fc472b8a021522386c593111104fe09f88aa8dbb21d446e46d5a36e3c02369c5c10a511b0e2b88e40899b13340c1434f869e08b235bc3d9078a164411542bb85761b3a359cf331ea20db474946b197063d1c29c8db88d5744047a6469f828a06f2346cf3d1f060db474e466f87ce0fac180435986b2071a336c1310066154415c466b91124eac31d8182840f003400381bf02da02dc1d08206801f003c8244667803a07c44844661812e025463b4629865e165c30ac8890d9a09922f4c12d037e06aa2edc6291bdd1756320841309f6124a2dec6e30a9e0ae22bdc031047d13e61f283571d150ae627c8528804b009415c44f9804a2f8224fc0250f41071601281c4892700945e34485804a228a241c0250fc510a601288e487e300946c343ef804a37f21f6c0250e790fa601287c087c7009450943cf804a26921e4c02509250dde0128de086eb00943a74373804a4eca1a5c0250da50afe01293388507009414142a3804a4cfa149c02525bd090601286c2847f009496c423d804a4cc211dc02525a908c601292ba842f00943594201804a1ac20fcc0250d55077e01285e883b3009484a418b804a42da0c1c0250cdd050e01283f082834b2c29a89ce82334b2c29a905481cf006c51640dd804a125c20b80070e9d03262ef81d8818b025c44840c181824eda05dc285057e093a056c0970cad020e01286170ac616349d590a5111101f622389aa809b1e9c4308426804b185401286eb009901260048142804b00941f980ad0dd2012202bc6d5022d013601283f3009319d434b869e804b0324062804d0092127c0c5842901762dec02b8b0d1646007c03e81f11676020c06e802508661a3206ec72b16f64fc4026408381762dec39580c9018a062c2148057164600fc0268049093e2c3400f879d209a084c335866d08b22be408480e680af1cac06480c5009a012424f818b085202ec5bd847b27fa015c21980830d1a2ba4575801f00fa4b3c062818b0852015c21980830d1a04643958b7b009a11ec05d93fd018a012424f818b047a08fc574801f238214bc963816f15ea04c402840838e562dec026847b01764ff4579801500ae10cc39580c90316090411f80830d6e10b421784b50ada03743e2915903b5037606283770315015e02b872b16f6013423d80bb27fa0314024849f031610a4574811901b9015e062818b08521cac42b80c5009a012424f80bb16f611ec8d3801f00ad0326120823f01922bbc9bb8b7b018a0134024849f1606007c395818b08522c4c01f80bb0e19039e89880e881932dec395804d08f602ec0644049818a02ec0268b7b08f61cac3368667096602542bd804915de03269fe8b5e80932dec06286670cda013425980950af619ac02486610306244c0c58429023202ec23d91a708661e6c843879d209a470406480090e5605040738b11042610b40fc84b500b203a2073c433018a10a45bd872b036a07e410981df01cd07e6219872b23b2063a0efc52f018a10a40268b1d1c22119c2164141809a11ec05d80c50cd62dec02486610cda199c2598183012a15ec489818b085204648e0852f0f36421c06480090e562bb457592dd0a6e084c03e8afb15ee0504371818f0ada14a20c5c0c5009a2dec024866d0cce062c25980950baa03220ebc1b5234a06de3ec814a83172dfc05d80c5009a127c5bd818b003e4e120c5c72b008e01345bd847b0f4e217498a8b8a81772d540468b19018a02ec0448b08830700ac100411987921caa062c66d0cce01342578b7b11fe012447484ad20da031205dc4db030501f6395803f0f3e1ff4482404d96f6013434f4057a59a241a026c04d003e0054120823d00ae0d2c1ba40578232075c026802100ae062c5934057809a007c00a83ed07d20fbc1f188c911fa2472026c72b07d20f8c34f80bb009a021c03e81b703be0dcc02b85cd121207c40c5803109f224720c5c72b165e062c59c41df8d3e148408c41b7879e046203ec04d0176046434f81b70bb616f4003852f010e1cac01f87a710ba090411f8407086601f414941b782321a7c395804d007e02ec043809b0d320fb411e83e907de0f8c11f91fb0f4e0a9444581f9000e085c0db85cd00ae077c496816f164e14dc28a42178e5615b42b893e116b107e6043872b007e0f8c1f483ed07de47ec23a84770b9a06dc2b89380836f0f8c1f483ed07de43048fd404d96aa) (ReplayFast.packedGroup 6 0x1d14549862709622a6427d818302ba25642e58ab3068e1a1c39b415d828a0572258c62b0c6618dc3178aab13f62ab435b85f886170f941bf85a30b4e16d455589590396423c0ce8a7913f60cf41d783da850305f40dd40c38fde1eac2e285c30b7225645598aab00b21be430483450aea06ea05ac6230336020c3e587ef0f9242443d6839700ae2a3c27b83a1145e0aa411c83a5156a1e4c1ce8a4706fe0f74104830b114218ac14086a1152602e406180b509d2060c31583c909f62a64319862f071f2aac93c8aac8617188c0cd820901061f2c43187ef0f8e22543e7839700ae2a3c27b83a1145e0aa411c83a5156a1e4c1ce8a4707ca0dfc1ee864d0c0e18445568a930172030c05a83db071e13a4472909b15320cd4258850f0a362aac20d830a866b012c02c81cf12b10c2e1f283dd0aee15e438d830b02f20cd453c44e98cba17142dc8959155601640dd817d02f208ac4fd438f872e0e74523819b0c4608241d28ab50c222a4c05c80c3016a181c55680830f96218c3f78057151e13dc1f283dd0a3a0e3c4ac8059037605e4258865d0b7208ac555817d13f512c631188e50ac62a641fd84a108820fbc20d8aaa871f147431185c5250e073c47285631556012c54c83fb0836110205ac8f7067a0d141a38a7912b22acc05a838e895b1844549415d89ee05720cdc083072e015c54784f7074228bc15483a5156a0e74523837f0276080c08b8aa302c225642da815d868a496a08bc7c9111a235c3d684f704721e4c2d6860d0dfa150445080df8eca143c31587450bb21692041c39700ae2a3c27b83a1145e0aa41d28ab5022e01644ac80df03fe05740b084ad1546020c54940df872e015c54784f7074228bc154811700b22564025811301aa0f941ee81cf0cba066c07080df15321b3451a44ad8c4e0e5c1ce8a47074a2ad42568ab30df20d1c02b8a8f0b6613dc1d08a2f0552045c02c8959022608e43c983dd027607fc0b08aa30e32183418b84b10c56229c42688c7111a1cdc21f85428963327406a8183045a07044fd821319290c5e06a8316895b0e5c02b8a8f09ee0e8451782a9022e01644ac804b0226035411c83a5156a1e4c1ce8a4707ba172c94c813b03fe05741018161154616b430686fd01062a4c06288a7109a237c446910d0a861a6c1fd84b3062f197c27d822d153203844fd40c58c56060c11684fb13f618dc54c408388f61a841fe86c10822333202bc3a1072e28bc1d28ab506fe0f740418a930d42031432a80570cbe13f42858a9912460aa405392a50f92044c153c0d501c2066e11689fa80df0f942584057872e03140378aab0106195402b85a30c860ba2062c397074a2ad41d08a2f01062a4c3508611073a291c1bf80c5054e2a6427e831703060ba4311804b03362a8c4ac910d068a051493888da862f0dfc2e485c70b8216ec4ac8ab315462aac1a281450df213d417642e9872e0e9455a83a1145e2a4c35086c1073a291c1f283e70306081410186230256073c551892312b2029c0a28c86854f03141cb83a5156a0e84517808315261a843088793073a291c1f2837f09d2015c15382e9221a1da444c8aa30dea2acc2e08742860f05844ac42e989d2237446f87ad114e18cc31b862f155627ec55685bb0c3a060c98d850b01aa248c15480a702250a9e1cb83e507ce08e411b892312b2142c09585c903fe073a062c397074a020c54980c50cba0e5c1d28ab5074228bc0418a930d4218441ce8a4707ca0dfc3b488990dea1d0c55940c5956a1e4c30888df0cba18ac32f865b0316192c54c89fb09d24b6a041c397074a2ad43c983a1145e0e7452383e50c4e140c2c485ab0c56197431e8aad0c0e020c2568aa3018a1c0c3f6818b0c962a644fd8233109a0f442778a1f12460d0c887804b00ea1a7c4ac40c5872e16ac03786431555020e2d58627072e0f9455980830b5e16a42db8aa31556256420583170b1605844e24083872e2acc1cb82a71546102c1d28ab50b5618f455686070cba1624281862706fe41c4227804b0106256417488db018a1da2174c397073a291c1a3865d07ca0f743d587ef0e6606ec0de871b02f204ec2b183810b0e0cd4555871f14f10a9e1cb839d148e0d1c1d28ab50b5618f455686070cba162428183a1145e0f941bf83dd0e0623043f688190e661c6c474895911fa236c41b838b05d204ec1618385039e287c02582a704d60954183833314f123f61cb83a5156a0e74523910d018b1a6c06248e9828a06f4176804b107211643d783fb0a851c0e303865d0c56189c3c988d7111a443434d818b0c96190c54c89fb155623fc28884b307f614f22d5c5890a06189c1cb83a5156a0e7452381830b4617242e385c10b7625645598aa315560d140a2860d09ea0e2a2d2c5f9155913d641c90890fe61ebc46081b90a8215cc30443d187a21d0436f8716895b169431385030b82060c205839711ee0f9447e84ad09ea1c0c93e45a587420e9487844f58ad6158427a873e8b13140c3138397074a2ad41ce8a4707ca1bd437c86fd15662a8c2e1873f081623a40c1856b0ac213d60ac806b8dd216242964057872e0e741bf83a1145e2a4c1d28ab50096015c491806b00ee092a02bc6a10552015a0cdc04b00f201d450f8923054e13d402b406f87420e5c51783a5156a0f941bf85a30caa16942d385ab1546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc1d28ab5073a291c1bf862300ce020c1eb82a1146a016404d80bf03fe2a4c35084f100de27ec04f86370d9a2a6204fc6110f26229c42688df10e61da444c848d0dea2acc1fd85c30ad501be1cb804f12460e845178083054228d4078931a80b30e5c1d08a2f01060a8451a83d307ae019c311804f1246015c54783a5156a1e4c1f383dd00b24c5c4ac8a9909d6031403789fb01e2049c0928507022a2a4c3f790f480df0f741cb8623009e248c1d08a2f01060a8451a9317153203141eb8067074a2ad41ce8a47013e2aac2dc80a70a0e02d454988df0c221a8444c806f1565027e1ee83970c46013c49183a1145e020c1508a35262e2a640628057151e13ac02c895907a60f2c1eb8067074a2ad43c9839d148e0f941bf83e702fa106c04f88df014219a42838a930c221a8442587691132225437a8ab30afa1c6c39f40a182fa049c09580d5009608940bb82808107188c1cb804f12460f9c1ee80830c5602840628a990a020d9c0c180f30b72037a050c0830c9e19341cb804f12460e8451783a5156a0dfc04d80bf15261a8405088770916116c05889fb0c6a18c41c740b1872e013c49180bf0c560e841ee822d11c6046c07982e9153216e43198aaa8107019c2978397009e248c02b8a8f074a2ad43c983a1145e07bc1bf8083013602fc0ff8a930d82184435084f10162028443b88a70916123459e8b6101220ffc08e81e481432a4c35080a081631a8430887930466229c050c82104fd020e0338623072e013c4918057151e0e8451783a5156a0e74523805912b2020c4fd80c30161020e1f38397009e248c1ce8a47074a2ad41d08a2f00ae2a3c311806700b22564050812b024e0d1411b879311ee0dfc07980ef01e22a6451a84eb01061fcc3f783db113e0eb43038a7903222ab2041c39700ae2a3c027892307ce0e7452383a5156a0e84517862300ce01644ac80a10256012c1a28083037902861a282370f260dfc1f383dd09ce141c05a80a11526237c058861113f619643fa8115024a03c451a83ad01c229e208ac65f0096047c0dd8179045d02c646f82330f260dfc1f3834507b60ebc1d88a79146a4c5c54c84eb01c204ac02580b081c30f941bf865f0cd2141c54986110d4205143b48ab30dea1c9439f40b189d608cc297879307ce049c05880d515560a040be841b0fd61fbc43c880d112a227c261821f0af218440ab40c38466019c3118397009e248c1d28ab5073a291c1f387f3016a04ac025805912b20d1414080b1155501663118058816b1e4c2738507095a229a058c5b9014f190c0c140a18f26139c28384ad109d027e3f981b9010704ec10440678c460e5c027892300ae2a3c47b83e50b46169c2da8aab12b2058494381cf00ce004c0588208809f0e5c02b8a8f074228bc041809b014e2a4c313804f0b5a16d4551895900b30584104404f872e0e845178083014e2a4c050809f0136015c54784f7055208e41d28ab50f260e7452383e507ba013c55180c300b202d408b860711421eb408a80e10c8e2a62070c0e10c9627ea08bc65d152613dc556863911ca18fc5558a9913f6106c07081150f8e1f2c43c8863030102d61f2839700ae2a3c0278aa300b20f741ce8a47074a2ad4041809b074228bc0538a930186189c15480b5022e2a6455986f9054e059a02cc05902ba17144ac4167868e13dc08a87cb0f560854951411787ba0e5c1d083a5073a291c02b8a8f0106026c517809f0142029c5498627009e2a8c55a80c3016a2a641548117054e13dc1f285c302ba04543e387cb10f2218c0b38aab0836060626189cf0881059e1cb804f1546170c037415d80b20c1c19a411789ee08e43c986071142196443287f5022e0514559815d00de2aaa0aec793047213dc303884b112a228443e88a711be0f941bf83dd08360574387876482bb1d143c8871b0aee177c26041458f26229c46f88c706fe0f7437c92a30eca1c6c3a28790822f2a8c27b85c50b722564555834500b206ec20d81812382110205ac4f704722ad43c984fb030617142e185b912b22acc55586f9016a2ab430388a7118e1c7430440b589f6060c05a8467095e151435d86910be9030e313862b0c9a031454c84fb0306170c2dc80c315662aac46d88990c5a1a6c05a8aac818b18ac31986370c5e2aac4fd8aad041249e40b38704809f0e5c1d08a2f0106029c549862700ae2a3c27b82a904720e9455a8793073a291c1bf83dd0c1a05144ac815d0276045c027910d11be229c31580c5038216fc11580df955618d44fd40c58c560f941ee80c50306035427d81151532012c319863720b22aac0ce89fa809f0dfc1cb83a5156a08e402b8a8f09ee0e845178083014e2a4c313839d148e1bf40a2895902ba04ec06f81170c1a028404f809b05521e4c1ee869b05da0e2c175833d1566172c0cd876511be229c06280d505960454418804f0f45066e31384f704721d140cd884d111a150c1fd82cb096620c418b87a3009e04520cdc6270c5612c40c184fb1531037e3068793107220dc3d788a711b6037c2a041458dfa0d1402c8145037a1ea43f6415d872e0e845178083014e2a4c313809b041102d627d8a0081070e5c02b8a8f09ee0e8451782a904720e9455a8793073a291c1bf80830f921f2c3e787ad11ae1eac0cd830b016a2a8c30686fd221a22843b286a10c56) (ReplayFast.packedGroup 6 0x1a0425844e984e61a045b344b184c62d9a246c3f5054a009c0098085091a2cac01084c30fb221643cf848d165614dc010802707ea0a9453b8b6700822c5c9c587e7160e4f645c0448d85d22d1c15283f5004e004c03890d7037e16142cb848d095b0bfc10390d2891b2e3c5c483fb0a1e08dc11a8b8d0e7614d4398896112761186311856085d30a9411a823305d2000c00a848d17022d4c2f080ed03ce2dd43fd8025110a490c5c642e9854a08dc11982e91656130c3ea87d9210e11842568b7d008e4ef2256c02700e20fd400980850f3e0114256446185d22cac26187d5210e1ed411b823904662bc401c84b100ba063c8ed8b7c85d30a942308af1007212c45be83f505d22b9c3cd42e9807208dc11c82330f6a421c02d818d04ce0c0c174826316ea0c145b344e785ea4d4a261c5371a1d12c601c8237047208cc2b88437031e01743d987de895b49ec5b3448d87ee0054010801f16562c1c04a8013054a04c45c2448b80ce23e2244c2f120410ffe60c847d183d0e962cb93e0872f0e5c1d28015071a006c00f8bcb001a0ffc61b8c13185e03b45fe8479a2c63aac1e343ffa4160bc41f1831f04750e5e00d8c39003619dc61f83a5001a006c1fd83ff072d119e131825110ae098222ec2f105ba110611f82da87ff1ba42c6842f0da64c721f8c1f302850f6e178855487af0a6499343c7a0ca0f1a1eac21313fd0f4e31c85fa879f04bc01243cb87ea40da1e3c3e3078b0bec0a143b58cf22f8a1d2c38d003600541d283b520ce30ca1dac01b075719e461c43a582620a9461b43978cf230ca1c6c01b00422fb21b7d20b06e245c416cd16302850b5633b8bf085a7033c2ed86be85a30fdc86542cd8dda0fe48244249867209bc0a1407387c20c7c13d404da4160f0c12483630d9a1b1414e86cb052e050c1da836f072a0e648bf86bb059a0b5419282d300e60c8c12e929d0f2214b472892770496222432d865d002a001c018802d07e20132166c2490786482c14b8143072a0ed4129920b04920a5c1da83c302860e5442386c50d960e6435d829d263645fc1b786cd06c600540038009001600c401a802d105240ec3c8838d0cbe190c23c932d1c52013602689b503c5047633b8f62809b0e940268f890cee3df2026c11d0e96234c815804d1e8e3d3471991131b710136815804d059a44049a342cd8f7632cc8c28dbe823b39b402685e30bca3d82026ce99023a381c02688b11b2e14e476342498786482c14b8143072e0f0c905829702860bbc16882d905ba097412482cc85a30f0c905829702860bbc1c086cb053a1b3437286eb07c60f643c8865b0cbe1974321863d111238a41e2825d05ae003409782d1271a08242b282a3223602841d2812f075a0a941d58e92878b482c14b814325e638a444482ef07c60e0414e824d1cd2094415183a10966158400a803108e20e941d683ab1c0e3a7c6098a2d1d250eae1d58cad1b7239b46978e330763021c33343ad8cfa3dca1d5d101141615bc36143a59eb23d4c7aa8e951eb6393c7a1424984924bb21cbd171071f004482542cd80120b321c5c889231a1d3a1b3c3091c490d8631f92228687021c01b810921e61e6a19ac4270a221192026c0470ae201343d391a708ba4eba18bc58d061714b4183c52911124eac31d8617268a060a176c095079d0bae31d84fb03050ba601882f104a10aa63208492854f1c7c37f42a18d023d62140c699223d09fe172941b23ed09ae9378f5884af00241638257105614bc3da90970866245a12bc2c722ca0542117d2b31d0508ae6528677195108961ee83e7053d087e0a986a2842b00d4863824f05c2099c0a889170a5e21220f2c64102ed070607a88ee837b138445183c7265d06ee18d832b050506e60188b42833710b444484450b2a060a0c8c35d04f50606281845682ef00cc209909709f612120b3c42d085e13ec11e41459186189c1f99037218e02e40a241618c4e05ba0aed34f04a505161ce820c824f10bc2f481ab0382116208fc32f021e488c0d840fd81fa1cac082411d823a10d48f8411da3023afa08dc47d1925045e05f86ce822b3f5c33b8fdc81e7152407e40f1a46205ba077c8892756062a071c5f30a55038604480170f3d037e1e2900e818b1e4c1d592148187111c21640c18dc617ba05fc3c30f2102d61f087908163152c87540a789a646342a58545130a060a050c417227e103a007c00f06e900960128828813f1b8c2a990e8810718dc8724073871a1d64192837a80df187c281818280cf141c06040598b960d8439f40578e464ab2027c3a5073a0e841cb8a47156a28bc02b8a8f009e248c02c8aa300ce01bc34d86a11526189c283910f096600a484b406f872e0e7452383a5156a0e845178057151e013c49180591546019c30685ad0f2623dc1bf83e707ba443446d88df11c2235c40d806f0c4e141c8878127010601cc54c84eb114e18ac31b89fb041203bc329822a80e74c5c0798a3513f60ec4150914501c60d0c4ac8073143d020e0258233046e0f541eb807113f6256453c80f100e628d450f825704d501be55a8aa3221a237443a88db111e237c5178a8f00ce1bf430685ad0f262a4c36084f107fa12242a1853d027601bc453840f173901be2eb8aad0c3a0822033c09b017e2a4c350860b0dba443202cc397009e248c02b8a8f0742)) (q (ReplayFast.packedGroup 6 0x33b22bec6790032366484680170cf2458c64d83c70cfa0f7414d8ed1063609922bcc1b50f6a421c48b9183032515de240808b0bbe4052187c2c5061d15d63408d208adf0f9c855456b8cee2f922b1c5830305110622085390a763e3a2aac7851c45153633d8ca8895f18443cb869d247a1d9a1dcc50708250e4e3c3818286b719dc71343438dc21a4433a83430dc21dac388835b07ee0fe41c983b88907198c33484ae87731a443ad863d0bee198c41343938dc21dac1a1871107260d6c1dc82a287271e1c91b83f907ee1c841c986190bed0e4e348876b0d761b84388834306b64e941dc8393090509fe3b1832504fd150e31c859f0cc617ea2a0c3f50dd6508433a43358f4e2184438833508390c6e195831b028514fe01186a28a7b1a642f98470869b125c1a685c1082d14a624b92350cae13da28ec009055210ba280c6e90a5913de870925109fa121227ad2af1c41082e04a802d0416004a278c47d0231050623f814089d30bfc80d44dd86e6105a266c3f500a2004a265c35d038d075e00c81d680e300c403844c98a2a34d2261c4d1099200cc24281770402105a258c0ff13b60402247c3f90dd24922003c00d000e16f2057c7bd201602bc20481ef27351236240865082230d7c08892a6847317e42384235847208d4054890a8917002c12944838db6050a234c24f049a00c433744658d621aac7b844419b9e375429a8dca885704d4378832304fe0b6a1eac01d17950e0e247818286871b844024313a4520bc411f92b085d301045eb416380120cbc39781ad02c64a62147c47107de2222140c84704ff076c1c142778a9e3842134cbfd007e2f5a11ec4c9231902b6056809706e6132c91a41f385fe434c0dc88690e29076e1c9897d03e6076a11bc5870a96060a118cc3f0cee30e210bc12f00660bc422041e9811214fa0f3c75f07a9079624a848f09a208049888182819b0db404885e508ca21b443887fd105e3f840f582c9028e2072065c0cb277e03320edd351028507063388714834f110c0c1419f89fa142c07f418d8606076a0b2c67b1871048e3328ac081f7132c23a40f581f62482024c54f0dc6103c024909680c7048c5be8063170a16340f440eb8fca063a063c69724b901c6832812d06460bc411d406380c60eda032c0950e79018e07a8b79046e08cc0328b4700e2111c2228b8915e200e403187b70f7241343f2818f031a15b41818165168e2bc401c8237047208cc444826304ca12d414781c101d62c5c07d885311f501c607a8b79082a031c5788065168e476403840e989ba1332038c52f007208dc1198070818f03d45bc8029082a489c30f833b085a087410b40c3867607942164071969a063a032c0f516f201940968b2b02662dd40388447018e030c3e98881027a2e3c5c48b530012105453b852f16ce09fc4218517171a2e4c2f082811701031e07a8b7900e201940968b2b003a08c458340c38a9a343a038c065025a2cac07a8b79046e08d411c8af1003201c43dc87d91cde343c170852f1cd2105487590c7070a031c245407180ca04b4595801901ea2de411b823900c6030c038805a81872d4c01b8b17085e10b42b684d501d22e02038c06504ce0ba4793842e80c708dc11c843300c62e24133826911222d9a032c0f516f208dc11c80c3096206b40d58b89060601c41de8af1033e10bc21984450cf62d9c444832306320cbc3248b750e82060c0d387b900c6099c448406380ca000403141a781ea2de441782c705c2079c0d38b2a83cf00cc2ae8172834f20bc16382e10fb203d45bc823700320c4c6878b8d0a5e120c38c419f888610ba0cec00706e903a6048842a818703d45bc81a701d206740cf80f516f2030c07a8b790052087411e40e981ea2de419d80f516f22bc401a80f516f22d4c1f98013010a03a42468276834f2d4c07a8b79006606fc0f38af101ea2de41f98013010a0d0c2b6842b17021f9c58b81a7012a2c1a0d3caf1006e08dc11c80170f361ed402d81a705d30ba45c4442b846a08cc2f0846911b10d0e07a8b7907e6004c04281b101d22c1c1a18b1701ee22221a1c017046e08e4119803706861e6c25a87b5085610cc02e40e9810a08d411c82330126025458b8b81006e03a20f3c1bf15e203d45bc803316a60fcc11a823904663a140098085091a2c5c13b8037012a2e04074c5e103ce1fe43e1915301d1123611a82330fce2e042f081e70ffa21b48e54277960e005c1198b1722a60d0a0cfc48d0b2e2e3c0cf8e0f06ba098c13b448d836201c41a99337039d0ba61348b6681eb1234578801b01ea2cac29b84c30fb221641b58b8881eb1234578801b054a08dc11c84e909e22d9c0918b7d07ea10bc4448433096a03d45c682e900ca1edc826886b09ea2c5c7158b81102e2d4a27ac239046600dc1a180e9160e021486742e984ce06e207ac2e9168e006c11b8239046614d420388550f6a0174032803704ce2c5c13080f901f603d445f891489e3123457882a509e22e3401d801b046e08e40dc826700b61ed43cd80850d020f2c5be44f1891a2bc401d801b046e08e429a84f116fa10dc980805c89e31234578801b054a0fd481b80850f4e1f42274c2e9168e048c2588b7c834f08dc11c823300b60174133843304c609842168e85034e23ec0e0c501038112c62cb81e8891b01c42468b7d09d2) (ReplayFast.packedGroup 6 0x4424801934508861354268873503050d2e1a5846f07151606044801d232d1366006903301e6497442285c109b2060a2a3c5470b021492239c5a500120034216870d0402060c84f84728b5f11142bf842e81d7084c04681b501d646922d6c59f038d16ae046803700324ed454645a98fb605422d3c6771f65162e33b8e708b13162c02285888b17162c67a803b17a5162e020803f0b151696222931084534af411486491111167e1ae931e8b1700dc5fd4589807e00e45ea4411894e10422c1d4271d3515f671b85df1c8515ee18d82628af3021c00e879e89cb19dc72e44e38cee3d3a26bc481003a1d1a262d199261512fe0dd8262897719ec77844b78cee3e52244d1a50fb2054222fc47b02ad11360068374888319ec7a4443b918605c21acc03527720d6417b81cd212d10e61528eca8853179c0c14427890e43da1e0c7130e2e170c91943b98b2e4a3c2f481bf0c920d3a0edc1db05bd0ede1de9240871303dc9044311993232ac1b68cbc80c70edc0318888861f0cbc0d842eb85ba08fc44d421d843a4632156c08b08fe4ff2062c23301890aa62ac8de484930e9c18742278dea1102111c3510491085600d890284170d7c46441fb805610a2063c0c7218d030e22380c283bb02447ce407387be01ca0e8c3f718a9067e90584be832b171c226418f825e12220bbc3f7041503062a780c0829700a453b40e38dda038a089c2ff0af502ee01a80ba81eb0fdc4c840f3805e2ef2072c02714ed037e30c82ea80df170403740d98dc21db203bc50b00ee2eba063c035082e449c4f4406787e6441202ac88310be222c01e82a50ae201543d38067018e12d4213867d08661a0406c80df1d2e3a4c4da84e302ed037e441885f096a15c4213843311160a9440e8e4d1e8a05dc2718d3281b310cc01e87a702f20a9406c8e4d054a135c26d81771a5d036606f80871cfa3a8406c8d0881bf10cc0048c99177a3a4a06cccd31be1031e063803d2052038469440d78012003407240c7854a036406b8e93018e326206bc6811116015472680d901ae0a9406f80f303f634ba079c04b001200340638c6d01cb041407f814d0772486a06fcedf018e328206cc0d700ce04bc09d803d111601543d3857101b2037c181830501ca20747268ee325e234ca072ce97136a07ec73e40df911620cc4419087032a0b2c0ee8e97136a07ec84640d9a7ce1a9a06bc17901bd02760488e7c80cf00f44418571210e40a40338211031e06d406b80d9013a039428780e122321a9a072c68118fd035e01e85711106421c0338211032a0c0c0bc84b50c92035c07a826481af220c42f8681007a15c421384330cfa421c0338211031e06d402a8179054a143c00480d7212e104c0a5852f08f6044a06cc2a5110615c401e908700ce08440c7809d01ae031c01e888b00aa1e9c2b88883210e019c1088195031e06d490680911b420c1435340d7836a074204ec883210e00f42b880670422063c0da8195060619e42c1817901aa09941e0822680cf00f444580550f4e15c444190870f6a217c033821501e6027406b8433084e067c07280d9032a460c02f419f83f633920a6c00d033e487206bc009042a019c079809d007a222c02a87a70446019c07981fa813b00f444580550f4e220c2b8867911021f4c84387b5001200340da8193031e0c0c1568433212e0aa4297814d04c6099c02d810701ae027407f8c74855b00f42bc42a99106421c01e8571036a064c18188810fa6002484b852f02a20b84188826481e70854033803d111601543d3888310be15c40bc88810fa6421c3da804b0832002425a821d084e19f4219843b0872425c20982a90a5e03cc0da814d02a2064c0c782e107120c0c131826504ce132c02d80d7013a0ab4188c29b07c50ab697884e515fe22bc4b140f3801208741568311001a0a74079914a86230024209847b096a22144358011177a371c6de909d0122117c2ef8ea2855b0024111cce5011e021c6de8bbd19010856033803d111601543d385710cf20a946ee8883007a19e484387b5036a064c0c7830304c6099c02d80d725e2354a0fdc00d053a04120e8c6811b49019e0338679054a1a0477e4067807a222c02a87a71106217c2b8867902f222043e987b50a1e002403384270cfa10cc3409097082614bc23d8113029606d40a6815103a23c3c00880090d2e2ef433a8ca90dd61b7c65182e5194d0746170809d00b6099c734414b802236a46d989910271044e44587a7110a21ac008808b0122023c22f85cf0bbe175c0898db3213a3a3a089c8810fa6220c84381b5029a05440c9818f07120ebc111935f03f5019e01e888b00aa1e9c2b88883210e1ed425a814b0116024404784b709761a046d081b50326063c1d78223101e1eb40338433122e0174156811280cf0024006841300ce03fc683406791021f4c44187b50096019c10a414b8d0212d401e888b00aa1e9c2b890290a1e052c6d4869724ba31fc0708d8e829705e444190870f6a00f40da8193031e18dc072814b098a10e4277805c82970ebc44087d310f621fc41e87b10446074409c814b05860cf433e831080ab01540aac67902a90156441885f007a15c433c8019002e15f42c49087001a458c2c582650606064c0ca80550422084c21384b5020a34da2c5c29b078e32d22c4c1790a1e358409c4583a5e2))) (q (q (ReplayFast.packedGroup 6 0xe4a027c4d3030a1a5c6f484710be210b49f081830a1211243c286cf20b23a1414f8753009e098a09fc3e707ba134c34b8de90a5e487c176842d06ea4f8421980850ada03fc29e8471051e1734284844308921b3c14f8de901b60e5c09f40d9833a03642698697085a066411e840b051d06660ce80d909a6487c9f0869707ee03fc29e84710c2e42a42b0413f880e217442c90290992325c74c8c971a0230da06dcf47195a34bc618801701b503fe216864300dd0366269869702e605d40c282ed041a263c3138470818b134c321863d153d02b685382bb051902a6004800d028612741f140a584de09c40a1408384de09c41f182fd0285018e04b8497069a188420b909f015a159202cc2f51d11015e8ee87a70839013e14e87570c7a013c12e8675067e0fe41b081a923e606c2027c01107b2013c3ab87530ce9013e2f783d90e8a04d40998011001a05e415983c302860dfc366825d04aa235405285a30d960a7436288150cea1d543a680d900ae016403181c3009e020c0548a5714ba296451c89df14b6297c30183410c6203142ee86d1260502a600688d50e8a0dfc74f80a915922b3c53e8ad1068e0924306883b0ec902a62eb8fa10bc2391a041c1c3152a2a5c4f98a4114ea2a6c54c8a9d0c0618c419e83af0bba1d9498186d12425013e0e1800d11aa018c2d1874506fe02a407f86371d3e066409f808303aa013c27681e10ba2174c7ef404f809e26ba0f0c1c306fe4c0c55b89b314f62ad41a383a1075e213c1558a3081072a845588aad0c1a020a09fc63703c204fa0ccc0091f42391c6a482a5097a3e4c9c88f9a827f0b147b88d3b1bda4a245418a89097214cc98140ff838603fc0cc82090c5e04fc27684eb09de246403b8a048413285450b89ed068e1d9441d824883330664506860d142d070e3cb87930f2a2b8209fd303027e0d1c50c41998c06181c507413fa606227c4f7883d049103fe4fa89f913fa27fc4fd860d0c5e1e5404140a981521e540e18063027e03fc0cc9302838713b427584ef149e01dc48f41998c1a181c530413f8c6e18bc4f140a994ca29ac4f28a7314de183431782330f26020e91f876480b303642d186690cc604b409a8133001205e40a1837f04aa123409f85c90332070c0c2909702520f8c2418209046a01640418a6514d2173c5398a6f14aa02a431984eb095d04fe06c85a3025a04d40998179035e25242dd858500b2020c53285cf14d629244f28a73147a1834275862f074e07843c9822081071e5407f86f7149a28ec52189e114c2298c27583a703c2181c34580831d7e12f476140ff94ce29c452589e7147e29b430184ed074e078431b822080b3002484b80590df61be455d8a8715ba2b6c5078aa7058a1a2c0f0841e80b3173c275805915be2adc54582c5044d01663c986fd150a2b64552833d049218bc30388410cb1015e02b8059035d03662dc877e814b17bc1ec8745025a04d400482b30786050c1bf86cd04ba03fc06c86f50e7e11542f98385035e190c2cc91cd088e0a74362818302521dd412983ed12920e84246840b099a0b9c56b8a9b157e25744938ad314fe26f41d380a5068a0abc09f42e78f2a1be456a89bf1252257c54e82e7150113364a78a5d14b2277c52d8a5f14a616dc31884f3095d12362468a5714ba1bdc52f448d891a135c565448d8df61bf456b445581fe036437a873f0bde0f640968135026605e412e85d90dea159c0088009001a1b3432185990d9619d43a68455091a13341138acb14ae135e37c8acc891b1bd42b3928d091a17846ca91411f1912366ed91411ca911565688ac90dee2b3a06cc5ef07b204b409a800902f20acc1e181430d9a097406c8455111210b42b6805709ae0a74246445588aa06bc1c2874109ae17cc7da867d1f8d135e370876f0e25036609681350266002400683fb054a135c444874101b23fdc33e8fd089af0fec32180570b3203642668fa881ff03fc15285ef025a04d40998009001a097426b8385035e190c2cc84cd1e71135e2f7812d026a1b3412e842d0b5503fe07f85ef07b204b409a80110d9a0f0c12e82b30d960a7433a875509ae16ae22a85d889af04b409a813302f210b426b8e971e6e4ae47a28f611a660b9429c84470b5630d226bc009028617d422383e304a60a24912858312f6135c79c82e51b7d135e4bd84d7158a19dc6b744d785ca32ac6178d2d1e7a00dc26b45f58dea159c3588e931e6636e494685e112ed160633b8eb281ff17bc1ec812d026a05e41e1825d056603fc1c281af0ada190c2cc829d102a12367a680090286111c1f18253051209f469d848d0a5e105c23d8f67252635c474f448d8b023d9c94991a90f7e32e42468c3c8b03318c6fd8ed519b63fd401b85808bdf192c14e922281ff04d4366842d08aa04b4004800d04ba06bc97480ff102a17bc2f9d0970ffe104a2f7cfb51f7a12f46aa43d9825a0f0c12e879107b2197432185d9835e09cc0e745d783c2277c16289ea8b6722241fa86c902d515362a685b288bb00c422e45cf9572294437e8abc8b8b19ec65145c3996a19dc65d454d8cee1532112c2250d9d08b61ef822c88c305cc0b6934508c116d694e930f111116ce652867f19ad11be01182d087171e743d3886b10ba483a0edc1db05b50b0616092b1062a050a1a5c009001a126481980f30696) (ReplayFast.packedGroup 6 0x16142ca842d074a02fc28481830d2e126c14780dd00de013e0278f4e80df00041d2819d089a134c44485850b2a10b405f850903061a5c24d84710c3a0a3c06e845921f20ddc037801f022f0084640406f833a11342698001111216142ca842d074a02fc28481830d2e126c238861d051e037422c90f90c3617346f48377029e01bc00783f70ada10cc923850f24921afc3c88195022e0b84121807b036604fc0b080251b8905868088d911b6e0b241b68dc8827f14dc4fb411784a21c6403c811680030ddc00040db810e32d2000c0db00de143c007844d033a134c34b8de907ee4f842b688c5010a10b4219813f000211c423d8161030a00fc69f8d0928264d2a0c2c4d3033a1134007806f01b64f842b686970a1e23142168433027e0fdc6f48085000211c423d91a702c3007c64c8cbd01da4d2c6558881004a402c8ae8cb8800310b4219856d0a1e173431c85f91c46187430b80012182007c0108c99190203b480d82f119550006000803f248e05ac69d413f89a6003c34b806f0a1e036c9f0842d086615b41fb8e071916390c2f1934b003e06144408e3f2016101423d848708e238f431c8a031c45036e09f823d01b64f841f78240827f01bc287800f09a638cc09f837d012a42bc9c6413f9d2637a4697808d007e01bc0078f510426178c22693e1195a15b41d8851920fe36e444183630d66421c1788cf105ad0446673801917b503d67e486771f89036e26993e1085a1a5c0cc8470815b347c33d8d52814f19fc6ab4081803e006c5e0406f89a602049c6842d08661a5c238847b012a029c0378de91a6a32cc74c801f015a497c71c40ad89a6020421693e10b761a5c238800f074a16540df81608103029c03783fb001e11340ce84d30d2e37a41ba809508da10b49f086390b7617e4332861d0c2e186c05684590d72039436d80f504a2020417081b301b6166c87c81111a6a32cc74c8ee51b7e01040f881b70af1044600f80211905036e0078375014e01bc04a85cd1bd2036a07ac0ad0d2e003c1ba80a700de4f8431c85f90c3611b435f82890d721b6c33283fb09a610b42dd845907ee492430b80950b9a11346f4811104f201e412181430e32045c06dc3a501ea32cc00f80da822f166c3798321263606a2056c37509a602540ce8697022e096412792ed0159045e9f0869707ee1ca405f40db9eea38e469a8e991a2a3ce2062c0c50cf62fd2062c3371e3102fe00784d30d2e1b3c06280be80df01bc1ba84d3086210b42bf81e1038501be06d84d30d2e37a49c68471010a025423d842d086601bc64c8d09003e00fc8d3406f9bd2003c34b84d301b601bc733844d1c2242ec29392bd271a0254238847b0afe161c0df842d086607840c18625022e189c3008897083204fc00f840524be217441989bb06da471c69e413fa71a02541bd8311197a075434b847108f64e3404a845b027e19843af8c78827f497c109802112e227fc4f989f9072207f4317880310f202fc26086cf09de053c488411786f6045c1888cc318de33140f38cc8822f007c92f8d2c81b701bc26990bb0d2e003c226819d06ea0254218842d0b0e15fc21981e10386060c2388e671c22189c23d8e0701b6101442e88331c62390c1b682c905c205d471f82e51b01036e00f8c8a814f036c09f806f014e134c08b842d03c3197c00784d30d2e140c28484750d9e10c42c680be822f045c26990bb0d2e382c0078e5f089a37a429384711cce38442c3857f257a0dec35981bf1cb6060c72c875f0c4e18940eac9ff1366075455841c38bda10a208bc4d30bda179c0c1857f1111036e06d81170386125c7a341c381b6045c00784d30d2e11c49f086390472185c06e8f46822f003c2698697085a4f842dd858d0b0e06fc23885e7022e060a0dfc49b0922060a037c4d30d2e10b49f085870a3601bc23840db827e036c053c0a7033a134c21693e10332105a06dc00f09a61a5c0df847508e202542f685e7085a4f842dd858d01b6045e2848116837f4f84269842d0b0e15fc1e481791bd24af4007844d0a060a4c03784b31cce384431286b31ea23d2c697837b1e9a079c749413f89a604fc21693e11e8e0666321820082c302fc3c886cf07c2141209fcf4709a61a5c238800f27c218e411c861721d5042e33b8c28801f0fdc396800e81b7060c259863908e1036633b8c84809f19dc7a4400f89a610b49f085bb0d2e003c3a984710a06013c24d8392809f134c2168697001e1d4c238804f0f0e0802027c4d3085a0ddc34b8de90a0641f40279123015a0394112404f809e0674129404f8a42003c269842d089a013c0ce86971bd219bc83d86cf0f121d4c085829f08e2093c13991fe809f134c06c8de90d2e11d421684710bd617c49f085bb030614243c486cf009e110c29e87850b364c241fb875102161b0409f8095089215b421985cd010a42a40b080db0a99061600f924681b7036c00f924716b50586216843319ba3dfc7a68eeb1a76007c0208426827f0a5c4ba83c48217127c08540d9833a0b4406c40ff89763e4206cc13f01b2013c269819d27c203fc4d1816101e104fe06c84d3085a22242ca85850a06080422c40e3806e42f206cc4d3033a10b49f085bb0a0603fc07187870306189c3c2816f037e166a027c19d09a603641ee83e707ca04fc0b98175030a080c027842d0a06)) (q (ReplayFast.packedGroup 6 0x2d47bb418b811e062c14f82bb134e169a15dc0e507ea44cc23d847f0cee331c924868f005a4d34051828b25f64d3c35f80a506020c7414d93270d590a7e79d818b97de023c0c589a7106244cc23f86771f12088660582e105920db4750418b811e2fbc418818b134e3dda0c5d13308fe3df4066ccb5269a0b841208e9a817b19dc05a8f8080eb0fd403a80cd017a16347068d251a0e062ca128d1e819b01d468e8d2b019a02f64088075859a01d43748307017a00fc70d40bd80ea02f404780ef1de21ba418383251c3d03be374858d04421734292934501dd08863d388710b1a118c23d90eb044203ba05ec0750dd2023c25d83f524923ba203ac2cd27f2117401f8037057600dc03a86771e0206146154075806e00fc1fa8495087219dc7168c2b0d1e163c09a89ab2176112c01393cb002610cc25a80e9080a02f423f854d053e06ac145807505a5125623e86771c5a42ec4d584b50866101215dc3f51c4e30a409a802700260aec03e8efd0b1e0c1c4d590bb086612d4202847b08fa11fc7918ca5269a028c14f8357269e0c02202d0c3080911764ad808f0f4e21c47438f2922720db425a90bb0961033615786e9060e33d42c681311112338c9e384b5019910e633b8f2a864b3c0c68f84b91d01063611382810ada0632026c3250099049e9d581268477482c11d405b8072016a08fc3f5023d003e018800e846b125c11a42eb8dd60baa1bfc12f08b90d761ae84f8855704b415542e785ce434a088c38d022108de2a28236841b189410640eb806e03aa1b8c4391d690b061b882c0824302441bf407980f206e2011c023024102c624a80b0899b0fe486a44c9825e139a02cc12f00b102be00f80ae87a30d7c1e8436580620d92093c12d024d130669b803f1c7512ee0a9838a89730db448044b39cae31348bc8ddc8963389c69189011e5112be60680371a09126e8cd8c008927124c5ec803f17fd124e01b803919f112468a186430aa91236267918c890f35f471d405b836a016a241c67f1b8d11d61528f4888e342747bd446d811632d222fccc12716311222ac67b196a4e2c61c444f8cf6392a1ecc67b07b10aae1558dd2889b3d54224c0511e8d10ee33f8c3e8863022465844298f4e21c423f91c31b99109e01d8c3c883f023c0438cca882319ec6e0440b8d023d4a200c67f17c90f8633f8f7a87b319fc73b43d387260e9a1e4c39320b50f0680183c123210f161fa883487871c2c297841708f61d1a1e0c52f08bd0e6633d8398877310cc02f43af89021d1a1d3c67b1f750d1e3d38346874b1a047aa41d9805e0764079414f8a5e14440a74129a51615bc094439f8cfe32ea1c9c68107250e6e33f8f4e873319fc7fe42e980760ba2168c089011a31b205fc499017e1362015c02b05a1018e04b852900c50e4e33d80011ead0e462af8342870702143d341e183c2033a003c029000d0dfe0458c9886fb12a447143778072131a1bac01906810d4e1fa9248869f177c80943498cf2344a1a3c8711b990d1601b808f098d096680e825922950d062b9803921810b5e2c882d6816b0fe405a41fd895243820efc6e90cc619742fd8546831716342d7842f275622240ef81fd0162062a19ec6650bf50cee44390b884ef00ac35140578a6a015a095d3a107e6163c09590ba8093153c024821b081e18e473241bf8a9e380c13b81bf07a50616014833b088e175421640df830a037a19bc6e524910aee2c782ba860f163c2ff8135060d06a60d4930903590cce34792c2823f099479f928f0b2e097400980f90c92047a026c04d04c9059e0b3922686470bfc8698613039a0b9a190c2ff21a6157c45243178f062202188c6eb064a076a03cc2ff21a6184c03c82e6842f1bac10b818e85eb00a422382f48617002417ac42f043a164c24942ed8b2e1502173c55f087643aa16ec59725d64c742e5872e85af1ba41fc81352552140433a863d0eae48b2103d0d70bd20ef419982f7040e224a162d18706d50af601882f10445001e1fc800721a9037e0f384010b5e037c44441858b1a161c2bf854f037e06140c14151a646054215dc6e3026a0c1c40942b3826e1bc42c783070bfd08fe4a2922c8447211c11f838080e70bcc3728829078201cc191822307320b72157c6e9062d0aae2cb928f077203dc2f4429fa1ae17a41de8389111109d600f84268243048413a807a83570d3c0d542939df219ec7d8428f812246f20e4c6a5039108960e781c906a60892077c54b01dd09e61ce80ce84bb165c0d840cb805e032a124c399069109061b682c8831713f40c542358d263812119d22721d6052c2e08456844f1bc409b830a844b04d481c42218a8a111420741fd8dd213ec44b852508161472095c1fd0aa204c430c863b213102f630c861f0a4d01a615e8507017a01a4095420d870e1e041cf90c684133cd49928e94840319bc1cd828c83fb1544098852683cf153c371852483c3140c22741d5869600bc16841c3805a0b420dfc6e31d4e189430d80c0836f060c22b8198833b12849134199805e152c20841958a96457a0c2c443081e13ec8c641618b26158a0a7c99702e904fe20b8293212d03ee258812b24360f8490040dd892a0e0a05fc09701f502d6371924880df1ba4336400f8876094a000c4d3001e00041d288890b2a02fc03780b509fd01be26980011112) (ReplayFast.packedGroup 6 0xa4e5618530847f390433b8e3a846f000c97882cd0b6908b66e6886d10e21ff441787f0844f11fc8068dcc844b021c64c411d8b3e4162001c0011a22000c7b480030239088e00081e2840f1ba433a4195811a34ca095d1590f89017e1fa80990025000e001805f002a04ac22d8099099904ae00181370de2017c00a812b0572067411b8194833b110c0ce4195844e000a095c12b00be065406c419980323132095c12b032a017c00a8003026e0abc0cc81450042371c33f80210cee36b20edc60f047e0ea20ccc1370de2089c0ed920b04e648e418f908f0506092c03d82ef0389065615e8002831b31fc00b8bea80070b34001414587361b52001cd110005037e1c68c010032360a06cc38d186200646dc407d871a309c00c8da48007017c001845b00fa036406f839b01ca0fd400a81350026163c10380210905037e07286d501ca0fd400a81350026163c01082071b25036606f8002814f054c00b8cac8007029c0c280031012029c0ca80d881eb19dc67940d9814e000c02f80f5028a06340a280d900bd06360cc8be481eb2f5400b8c6a814f000c05380e51021029e001805f01ea0634053801b080102060408c71002e2f6a07ac05f072e03d20c6cbd50036347a07acd570cee354a001c00301ea03941ec8e1a81eb000c1ec800300be03d40c68e2d181a051400c8d8c831b0d6c0a28677181103d602f8e1b072e139472b4003800603d40728e8c81eb000c02f80f51892006400d8dd91f2e051414940f5800639ac001805f01ea063411186771dee311c0a280191bad088e77a8c45028a00646e8418d80be116c0c6839718863a941148019042617946e586ad06f61acc9a189f8831b309400d8ef081eb017c0c680f50446051411286770332311a112cc45002e3302111cc25002e328a07acc43002e32fa001c0f504420c1402f8003019a1c9a110c67f1a4d054e5e5801f186103d607a818501ea054c0cac19502ce16bc22187c082a7017c0a9814501b206645e7801d17ed066600b801919110516098814481b3036416a801d0cee2f3206cc017003203620a9c05f02a630ac00b8ca882a7017c1158017021503d60a980f501ca3cc433b8f2881eb017c07a801b072e30b20c6c01b0319054e02f815304423bb4001827304c60c0c0cc422180be000c1848199819a160a0a9c05f02a6066462783971855066602f845b002e006400d8ddf199e1ab41148eb726860dec359821327e9054e02f8003061203340a98c1500be0e5c608418d803e0e5c5e4415380be006c2c0412b888e16bc216819901d10336109836d0bca438a03ec58f279601f202fc05f019a201a077c251105a094a066c2cd01de04dc15780ef00be0acc1ec867b0cfe095409586f1026e023c0668035030a0ae46fb8223064a317a066c6f1008219fc1fa9249011e0332095c1370de20bc42d082db07660ce41f2837881df04ac02f818d0dd20c1c227818d0256054c047805f008203bc37483071c65054e374830707ea49242c682af07f6054c1b888891cf6073e25a818a8357056c80d418d8256017c04780410f4e21c433f867b07b242ec25a8fff22723b42095c12b011e017c02080ef031a3ccc095805f011e0104077805f011e06343598bba82b709440ad8252831b0fd409586e900be023c924818d008212ec79e418d87ea04ac374924900be023c02084bb0d1a2eea095c05f0cfe0b8c02f40cd9e9e12ec7c0407d826a163c03e85af035604ac112822d039d02f6045808f18d9017e02f86f107ea492402f86f1077204dc0ed82af062a0c7c18182270b0e15fc2b682b3136a02f48b1814305de4aac8bf90c706fe12cc06684e5087206348bc8c14817b017c37883b9026e076c1578315063e089c2c3857f0566458c0a182ef255645fc02f86f106fe26d409b82b3055e088414f80bd007e00e42b5429f8772017c378813703b60c0c113856d05660abc22d84bb226626e414f82bb22f20ffa110c9b500be0ee415986f104420acc7668d73031a39ca15dc13705660abc15d818d053d10e633b8dde880b023c69743b980be04dc1578530864b14bc1708488828b00c40c285af028905be14d80a4828b41942a893a120b205140b7405fa4ae017a15dc6771af10a7e33b8e788443130425d405f9a22017a0c5c5e5227201d61b6886d11a21d2a02fc05f11e201d2066c6771aad02f633b84ae80eb34dc02fc05f006e01d406680bd006e062c33b8c3f00fa3d3a0c5c03f22f5033602f807503160fec01f86771c82163c09a93ab135603940668458831700dc05e40df8b1e04d44d5931d019b19742e481aa817b039461c405f811e01d43d3800510e21ecc05e80cd280a3ec47c88891030a16bc0b38267188a10cc221805f021233040ca8ea9030644e42c39152819b02f403a80cd01be062c33b8f888317023c00287b308b6062c34d86771f0a3d3c3af8891030a059c1338c3f0866017c0848cbb032a0dec14f8ea08317039404780050f662fbc418867704423d3c0c58c3e81bf037c27140cd817a01d406680df1e9103367be80cd0d36023c00287b308b63d247bc80e51122059c3af8c3904ce10cc02f8109196a06541bd8e9b053f4d0c3bd85e5250503360728f771efa023c00287b317de20c47a480cd1872062e44881670212099c1dc40bd80ea062c04786e3097602f404786e30976)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc093413d858601d41e4835d03c604f4219867b04e90d0e0c883d284eb3f8c66882751acd082e01d840c81a31b840dc82ff0ed60d0c389855901a2082a0a9c01b02a5138e6b285351aa1136e019855727211236459923b24d506460c88ac2817712a414580a325f641dc05d827a83230fcc84e819088e705a403b80ce8897099c0cd4429a74200cc12988c3202d06460c883d1800613321aec04100762f7a150c5a5279a47340c1419185421a6c0c884cc85cf12349ee842885430b9c15043218abe434c30981b921a20bfc190838707a10a861508191800211cc9eb83331bce0d7412a80750322136c24a844a82430ecc0908e9689b7500c03a82550b1219ec05e84da86bb0ccc12a812f05e206141ae44db830a3d8c65a8c3909b3005c341444ba2860d4c8e681610de502f605e844b1a6511ce01993d7092a03a21aec03306b903a68e680e9268a4e42173c2e708e50d761ae8e6889af01e40c8435d86ba03ba239c4cd2806135c6f3867b0cfe12f471d8f7b008a11ca26bc80709a719fc33d92ff1ef512ce3228e2a85cf12cc5614191a1a606e417382b7032112ce25984cc899f0f343a144cd8d024f92259c4b3097b19ec25dc0011ec512e60008f368967379ca01804108e70bd433d8c39096211cc65a44b1802e15da239c19d03d90b1600d82c4864f008419341d5847a07520d3c02f034d01ce1398072836f000c0db42d180064672112c22505a1066e00b819a860f000c183406d826a01b215ec2bd1dc503fe00180fe80b7006402d411f865e047a200c23d08e507660238400817f02fc0ec4225811a08920cac09103290b9e17f82e6895f116c03a4051800601421e8c5c707a10d6e29c835a895b45cc445930a892b12942ae90e08923084c8278bf88907000c46542d185a2342223bc6c726590d3623f8cba812f27c404b4235882e104c1a692d10469118e01b83c2835b04d40d6445f8ae24d2a22ec67923163eba22cc08f23d9115624788ca8843427462f4335807a10dc19a821508421b5a227c08b18e102be05788668897021c6584447a30e4992094c1290f324a2a033c09500cd10e6371927e886312f489c442d8bca40ba214c5a5030506a6087832f03510b4e03b82d2829f02343ce87fb0bc60ff40a790c087fb02342b4419b806e021c1fe40e981d2066a162c03705890ff608486ae83b3003492e849903b211da0d9c00100e902ae297817502e607bc0d980ab07fa0172200c03f00722f721ffc08f012234321ecc003076f369c6034069876e01a212ec25d1b790ee641182c98842281a149c009059240b4418852f10de0a4a1dbc29d25e2136c931864b076d0ece0488430873328747aa4371807206d484942af8cee398204bc67d012d01a603487e6820300f415740978cf239da034c09709b60a74291810100d209820eac4d5012e06140ea80fa86cb13540c281d501ad0d862f081e886b70b9424443478bca373497a902e8673177c1bb41a7a12e4e448af93dd034d0c3e0a481ea82c70fe409a90ee80db16441978ae300da058a183ce6725ee183a0d6c591021e0c1c1b0830e80db01b40d641638dd216440b192a8864b00848c743078b221402157c36d055d0b8e610934685b714e494040638012003403187a0855f178c0f442ab9e7e0cbc97542a797b600fc24d4293a3ae118a11bc08f006e08dc8bb919711760a9a12ec08b190109062ef8037098d08de01b8bee83db4f340fd41ab85fe06aa0f1c3f51c19062e29b87cc82af007c1a340cd8bbe373203ac0751d3619ec07280cc8193022c2ef847f044e476c0644147863626220a2c5df11cd033673e8075819a01d417a81e2819b033403a8f36819b033403a829081ff138424840cd80ea03347718f4501da38dc31481e2819b01d40018f6080eb061403a80cd22924e5c219814501fe0a9429f85e100960fd411385c508bd051603a939705b6033603a8307272e02b400180510a7e450c2b688d9110a21ac9cb85e100960fd46e68455194101d603a80e5207a3b7203ac02700060fd4072830700ea0334028801305c605141fa8e0d05c203b49e988330482379c11b414581ca0a4a066c0e5015b110476f4075860e039403a80ad01da03340a2867b1ae6340c23e82ab1392055a0a2c0ed0122010433d915127a6061c8de81451c9e11f470481571ae2219c297856d115a222425a81471cea0aac6fa414786ca062c6fc41459ce60aac6f940cd860e039403a80ad01da000c02885e101224f4c4008833030e08dc1b681ed05960844181825d1c3502b605685e1012205149e98187100220cca06867b1f8a0db4066824103d6395c0a382ab1bb905162f0809127a6200441981871e060db41208b4f03d6387c94782ab096a36940a4930480eb0c1c072814510220fd4013800300a2004c076809100ea010433f867b07b24f4c7fc91bd1c9e37dc256839880eb178419291151dda19dc15780751e510c9619286771e56393c79643259e46393c792430781ca0c1c0019402860f000c77242e3a69a026216dc0031de6000c9f742379c5e4a3c15584b527a236d2066c091060a03320a0c01f0281000e00193ed046d0b56022803918550af60458ca083af07c40eb42bb811632b2159c0011e89089e00f822680cf04c403342af8cee46e47438f291e1e3c8c23e81dc853f007c2144237846e) (ReplayFast.packedGroup 6 0x34fa1a9cf6f23264b9212dc0210d0215d47ac8f5518b6096a1a1c67b1ec619ec0578dc10cfe19ec1f9847107a209540578117064e010433d8f3b07e60d4c1b284af1eda0d0c7be43658cf6450c2698f6d1ef215b48a38e3a86a71a042ba8f591eb63d5484e82e50a7226547af432781760b4e051828b066612a48dd869105a50bae84e839a81770a2c1be80ba85bb014435141d587d619bc07741178cf63d8c05782eb0082045c100867f0cf63cec16e869103aa078c7bd41d58d0215d46578dbb20ea022c1f981d485d7010417542dd815e045c100867b196a022c6e08c391eda3df41c48f788403000c247857483ab1a040ea847f04023f44628803b064d080623f82e50a764b74519803b182d07563c281d4822f19ec7b1867b008202bc12a84cd000612bc100827d08ca045c65a808b0f9a30c401d82dc822f3d1c6598117186d0bae03a84cc84030914337820105d50c3665780891d2908861c68221189509f613e825d17d90c2e75080891975091601a824484bb00641ea4245a18e39a407783e5240d04f6016813c84430e3400c8dda84171bbc34a8815048a0092020c0410d0219ec92a8f56839719a40e54041872601020eac67f0d023eda0bbc1d509660d92066c3f70d2619d2020c291044202bc020830b054a0094016802702ee320412e8bed019a082c43841778082088418582a5004a009c01680150a6e05dc65e8117188105de29b82a5004a00b42ef90b9110a21ac6e6830c822f11fc045820b11d9010611080af061601046e28dc90bbe13c46e1867f099a0d4c6e34041822e00b4110830b054a02bc1e8817708ca05047c386811ebe1a8c69f808f0081050601082a5028213341e28085107d050685c888b004200b415284cd0d460ba44da87a6822f05dc1e880af022e0c2c2328221073a3e1c65e81410bc23a8a1cec5df2172316c442886b1b9a32dc33f8681197632bc1a9c6eb06a50ade61b86811eaa1a8c69a9193058a3db2110c17708810106010802d054a1a8c1fa881f0cf608846bb86eb0082478c9248ffa82ef0954340839d27ca00d49bf82f3218e0adc372817700490e7614884cd030a0c2c05784111bce177c33d8f7918723a6c04884ac86870d0c1748165070f0064341430b87a2500a0bbc30b0e260e1c80182f3006a05dc0774395910a21b4246430b86be209418587e082ef0f7c35481770b610c5e29c831722250e262ef84ac841f00d40ad839d25fa083c20b406b8c7a01aa183c019179902ee01680bb066505de1bc83e506f20bbc0bb41db860e000c2a181da860f399c4a2830686bb16a445d43559b7600746574117a23a045c656417f82fe3d0a1a6ce9b07863d8a175d1eb24ed0b760018f4508ca3d1c3858e92846b00d424b8234850712942ad841684fb006400b8c80841b08342288710843f19742dd85fb03cd07e6349849703f1081e01a85bc819b37240668dbc83e700046dd40c5886a03120bbc3e7072a41ba0a9c69702a501ee12792ed224201ea0a9c3f9040d02be1e880ae813f154c86981b92216027c17586e30a1a0e8431c898f0c3a4c640bb85fa82331e3c15140af872602ba068c0011c69031621b8c38815f00c408c83cf023202bc33d867f0d02434c14582ff0372034401882551eae3dec03a86df01de07cc1af8354815f04640dc90d3015e1a0433d8255018a3f3c36f807506a60c4a057c2910232434c13e82ff01a200c40c8867b1e9232d47be82a50116177c6e6847f015d04661418119030e087c5f9815305e24d3482d85df0cfe3e042788f84843f0d3408cd40305ba0a0c0a980310522087c145934d05c219ec7bc85df0a6a04643d2847b0eba27a210fc5df0d020d747bf8f5b08fa087c03a8d3b05d230f4047801b20290d76152853509e2145c7ac888b00ea1a8c61d82e91a72006c59442dd81a2379a13ac03105f60a1c129415382a6061c5f982dd04ea054c0c3839f00620bc4129827d025e11fc045834d0bbe02bc6e6434d830e034411042dd82a6061c82d427582a6061c16e415385061a0406881531eb60d3403a842682a7054c6598f611eaa007c23f808b00ea147c61b415381a200c40c882a506ba0e246578cbd00ea09d40a9881e871314d406881410116177c3e68f5e86bb0a946588f53003e01d413a8c3504161f421a6cf871ee23d9c65c847f0116177c00f9014865b085461c4313856e0a341f2827a81a30f4406842eb8262154c27440d1a806034417584cd207a00c4152802507ea1bbc836867b1ef23ddc74d8e4f09790bae06881910cf63e44018812f0625061e018812f05e20baa068c0d1280503de22d841f089d034626680f705060cb402880310d460b0c257825505d2061c1a680d10cfe34f461f8f85003614d404793ce869b061c02880310d460d340478808869b061c16184af00a200c435182e90876006c3d3885d0cfe3e0488a840323a10d0e0478806865b133414180f7065a00c416184af0322054c0288275058612bc1a1803b08750d0e899867f06990cb60c384cc80bf014402f42dd83220e6a141c191088103de266800101ee06441d3940901da3a5a13ac08520cd049e65680871a5d03de26683f5058600c40c8812d002603dc04a8075079204b4373928f0b2e0b74093832d071104f6141824e81ef13341a1800107ea04b40188013032204f41e4928f0b2e)) (q (ReplayFast.packedGroup 6 0x28e02f845500be03940888bdd01ee33a400c80a31abe03a469d800b04ce06246ae85390232232c6a7810f00c233f208ccd6303fa08d46398d5b01160cea088c0e91a76002c07b80e502ba123c1da810f0cf233b46b68d03062e444c17280550622351a074c0a300be044417e80e901490446051805f119609c4347816b0232122a005c0a304e2017c347829b05460444129800b02c205ac4654161814609c414d82a30222094c00480e500be431c22980f71a76232c24783110ace34dc33c8d5d1a862f746748d4f0a720b949bc411180be232c07b80a30536029417e82ef091e34ec0c4805f11d622a46ae8d6319d2385468640a38d1e04440ae80a302d6002c1278251093e0982051c0a302ba03dc0b082850af50586127824d00124d44188830081470574571848f0146017c072828925da09b493b824d002a0b84177826306060d0c1128d350f3e45dc8148d431a82117467c415d80be232a088c05f0536044207bc0f7028b00c483282a3039e093a088c25f0656232a07bc05f01d3262c46540c98062419415181cf24ed020e018906508ce0efc0e7405f800634d469b868f067e000c0c4867700be07f40d3889104e2020404180c78de60a842528119018d020e00083f503120394347903b024235ec5f28d6918f6005c19c8d04810300d41fa80e9094a057202fc67700021a3c19f83f50312039402f80f71a7603241cb8081269a020c13282cf17b235141748d0a8193355c0268d40810302040268d4d1a8a032463740819af602046b440f78d1e05ac19b88f480bf00041fa81890d1e044402f816b1af635a46ab8081819231ea02fc0e501020b0c347833f0002000c0c48d3b0de618a407b8535135a20cc02f814506060cac8b682eb006233920a2c68f04c60994138829b0c2a0294151856d13a611ec35f86bd0ef21b640b0405f80020b84163830304c6091c02f40f7810235645ed8d5119f6177c07b83768223000400181890d1e4d34170808304ca0c0c1638831106604440cf8d3b0a6a138c6ac84050289067e1fa816b05fe355ca058cf282234d3417081890106099418182c7106240ac42d82c30002039486c856d263a145c33181110b6635ec2ef8d6882234d34145916300021a3c19f800303120394379831d06561afc1e3847b02221024736408381460a2c9a6868f067e039414d80a501064d3c96084a308ed062607282cd038e062400081e31a7626c40cf8d370cee2f946ab8d69072e10fc6d88d16833f0b3434781c703c626c412288f5000203940fe8305034a02f40cf8d3c838f1e14465419f8cee2f8c67691d51a05043609b86e310520bcc0cf831f1d121c4c08683790eee0922059c6e3059a000c059800d0012072c0e3854f2362105428184570cc60f3410f81f90419071e0018d310692000c166803b061e027c05981350012072c83181c71a5a114c1bd8d3f06da33945eb8cf705a606d44a942d3886e10f46a941cb8076039418740b3859a027c01d830f07f20b4c1a690db249a09cc01382f90026072c05989c6869b0b4c10382cd013e1b8c00181c908a60d3c6a78d6319d2350c6af8cfd1a1a2f7421f834c869f1b8c166809f040e0b4c0018453039219e444e88cd1aa6340c6bb8d1317c622e41a6c1b506da0dec4a942d380760c3c0d6848283fb0b4c9a680a3237612a4145847303f9055e04581568687076467b430f80061c2211bc53905ca08da182c167088a110c4488271006a12540e7878b03050bae1288253051202920cac19523c20eca174c43f1b610576171924905120572171d1631d56050c18c8eab014a098a13dcee503ab0a9476f40ef81de0754180827b25d90b76025801903190ade01c803719f90a5e21e844a852332ec0cd8d3c84ab00b483180830279072e4e39349039644a211ac001046909161c7836e839f02941519168834b3aac01a889101d209c4252877105461afa07fc60522864bc414e80ff037a069480f4165806a418c14b8164834f00d41418167239a11140c186432795059614d82a30522050a08bc00109e902be33d86811cc100ee1c9803a80830db42f1902905c500ee01d80af082100ee26684bd099a00ec1fa867b0cfe045c5018f7a807700ec33d8165056e069c266403b8cf619fc0b2802d056e01042668075000609140e7803b003245cc7b6940b069a3d220e7c3f518be108460e928f039e3182122c67b0cfe30e47bd8e3b0032045c12a830522f235f42b682e104a203bc12d835f06a21c1a0d3c08f005a045c69b82dd1e9206741f093dd034d05960b2867b08d9059633f867b1ef619ec0b2917310e2006401d84cd048a000c08b928f096a500c1a782e90d6a44547fd42e9a22a33620b2c4cd008201d40b24245899a010403a82b70cf611b400183f50cf630e4a018019007609548b982e905c20914263940b0bbe0bac7e242e98cf6121a0d3c373034d0ade020903c84b71b7c129825b01dd0a4617e90c684b71ce46ba420186da178c1fe808d0f3e034c3fe830e8283022c3e64117899a000414880af0cf6370433d8343022e00b402080af02824d34051820106ae11941808f4900423cec26684af00a20b7415b82e9093a0e0c4d641418cf619fc1a18117005a010405783d108ca3d2479d825b095e0b74174837d06a605041b28f7686fb3dfc69d91e31ee10d968f18d3d0f0a) (ReplayFast.packedGroup 6 0x505a05fc07b015e017409a8f5480f7017405780bf0d3603ec056812d041e01ec00482e322c64bb413391e5020201a4092810b1afe3d5c6198caf1a6207c40cd81090d0a243a085c0bf015e3a52080c0bf015e3a5434d80bf01f6017403d80af015a0024096827d1ea630cc1e183b7006e4eb469840fb80ba0b8c755916307ca4bcc05493ad076d02fe056805d025a0024006818502ce224410e8445070a09c413780fb268202fa07dd34100ba002408f88f300ba02b4448826702ce10cc004811f000203ec01b819b0202326c33b8c9e82030614096800904fa0f0c65840fb80ba002408f80ad030a08c205fc0a9065201240d785950306048c8af40af9a5219e402e8135015a03ec03180af083202fc085807b025e30e47b68d6f020232d2099c00907d60f9414692fa825f011486e410b815e233a07dd1ed01f6039469480ad00ba002409683ab007a0f0c00c9044815f507c6d3407b801209cc92692f300f6429c0cb825e815b02bc02e8045015a00240858f911f16047c25b410b815e01740228135015a00241528fa71f32047c2c540af80ba011409a80ad015e0a9486440af808a2a42056c0ad015e0a9407d40af815a0a9402e8135089902b602e90431e86002408f804e80bb02b402e8e35015a02bc0288e32815b02b4001850f01f638d2056c8b7015902be0228e30815b08fca0f8e1b021602b40978e38815b02b4448826702ce10cc221814b015e011460293cd04b233fc0cd8c8d03f604e2097c10b1122099c0b384330886052c0568e430bbe2ff49e6825919ee066c1a28c8b003207ec6c0400f8012003c20b41178c92191444440a382ce110c2228009213e028a063c045000e0e4409c40ad815a0b3406380ad0076004484e8045027233bc064c7890191031e056803b002242740228e1b059a04e409d8305055e3612056c0ad018e042e6478e34818f0024008924908ce09c40228003034e031a079c29d25e2039407f8333037903462ef8a08817f003424c80f30a2608ca021c043068502be05781170d2e042c05f800900d2052c2338e3b01a2322c67b829717f902be00080ae8217011402e812f054a042c0288e34825f01740008e52821739240018e4480bb017407dc679282d01761528a10808b017474d867700ba01140268ea080bb011402681c7054a013c02e80fb021612ec7ab410b81f6042c022804d076e03ec022804d025e0394448816704ce10cc33b8dc7187e3da401c8019122e0d2c3da830b0f35042e09980d11c6d03ee022804d026608fc022804d01ca071c2f08091025e03ec33b83b71b8e30fc9a08019068a03da07dcdc11ef603941ba8c3880bb01140268da6808b00ec5e181c7054a00ec76f93c700ba071c01d812f026e01140318ee3024217840bb80fb021636cc1e0802906822faa085c2f500522fac01c818e81f705dc0e3803b026e01140318ee30bc201740048121026600340e5810b05ea4f74173821d01f60a0c25a84c51dd5042e097803b038e017409b804500c63b8c004812102ee073c00e83c1078600e408582d4839f178465483c100520d045e441cb838e00ec09b80631dc617840088d1b076222ac1154177826602b601d8e1a808b00ec0998e1b00ba071c01d812f1b423ba4650801d015a01141d781aa815b04bc01d8da100ba328400e8ee9038e04cc0c28c2300720ebc0bb8ee280bb00ec0998e1b00ba06140e382a5015901760e382a500763b7c0e3803b025e0d2c77193c71b420174611418f80120f0a02ec039012200240068019036a1e6c3a387b508f6104c20b84330a5e01749e4818e838f00ec09b81bf9dca3db402693f28357000477140d5a5fe346a021c0d50086076401b8c02817702ec0fe419f84de11a20c6cfc10cee313c6ef8fc706b639720c0cf431eae38d41568cae829f098c060c16f04c902863908691005a4d3435f92fb0ee60c02014c18d05ba00a2024c3dd077a0fa2014c01d1791001e001854f000e067c0248029007610542dd80a08053012421c819f03561b8c2a78003030200a484b85bb0052425c23d803b0396053c060822e830301240cf854f000610542dd8180818317940e34049833e153c20785bb018218e421c8048833f1b8c2a781e72366067c2a786e32366079c30c81ab0e8a086c001821f037e102c0e58ee2837f086c0d587450a9e1b8c8d981e70c32087c23d85cd000606fc0e3803b039639f20e3c1dd177e21b20dfc1ab000e153c37191b30076079c3a286190436087c00180a183963b72024c1ab0e8a153c00180c1067a0282003c4390a9e399c1d48639000e04dc0d58745000606fc02485fb03be1fda0d5c2070356153c0018009043246c40e381cb8a06039422b41c78a9e086421c919f0cc6087a0d5c03b233e000c4058f0a834b334c12a419f88d643120c7c1b51bfe46920c5c08903ad061e2988ee308fe063c04d83f50dbe062c6d0924921a6061c0dc84af0625062e771809b057a062a0c7ceeb00023b8c8298e7c831300045e141619a364bfc70d415d86c6063a0a7d221030a3c12046c36d011a246c0a741518ebe2ac209fc031035504660a8836a808b00fc0228d1a8223167c08e81cd2621043e13984bf22fd03de02688f281d34c7490c82d0817b4ab4842842e814719ac1f7813e80bf07f405e400b81ca017c005811117ba028c15b810f1195))) (q (q (ReplayFast.packedGroup 6 0x35e00486a481ab002482f40d180120aa2064c00923c1031e00486a2817b00243f340ad80124a52054c009206d028e004817281430024295409d801214b2044c0090361020e004816c810300240ba407b8012406a009c0090025018e00482de80bf00240e14059801211ba02ac0a120b101469cb80fe80930f7c024404587220c82008c05902261322007c01b06690036004901e8017419c004c0510a1e00ec007827b0076003c0048ee3001a004400587608013018c02a800d05ea003c022800908020d2c11e84c30266017c077400b8076003c04e80550076003c0318ee9001a0bd46118051001600e42588ca1033a1a0c00c81ed1b41018e02a800d05ea003c01d80510a1e002c70980bb00c60af47718c231dde328401c84d8801b003401d800f1dd9017e02a80090802079426884dc801b19dc006405ba69a070438c90a90f01003e0058179001e011402d836912fd016e028850f00b6002c0bc804500be0bec09c405b81ae05bc028850f00aa035c138800904a603940058179008a0a1c1d0805b02ce110c0e6813902e2121408b807b00aa137c0a6407b80aa059c219800f01ae099c072800d0cee0a4461f405b80a2143c004825307420e8c143805501ae09c400780bd01ca003402d82a5001605e40748669268a0284996871902e2063415d812709aa3d1202fc16f01ad014e1a28d2e801f003c02a800b02f20394088801100024274302805500b60144152850f001605e402281f71cda1acc1bd822912ae27e40bd817d204d003e0078054801b00347bd805300aa0144152800f1e910036006805380763b9a006c00d00be3d8a006c0e51872015406b800b00b60c2402885730a1e05e40228009007201ec0b380a31d364f4c2f083c3229e35c43f48b7106ce12d423d81930422074c029800d082e056409c400d801605e4022800d13422434198810500ed01ee23a805080bf000402ac0551eae017c02a80090112458c68c807b1ebe02047ad83b7001600e4028805503a23d4c2588caf13160952040c0551ebe002c01c805100b619dc3af8f5d01023a546dd93250bc61d2424880e11a6232bc66983c68103016c028800b05ca14e41ae82da80f70154008909d26e1017e02f830300f5017e04480510a1e035c13880e522c60154152800b00124bc413281d9053602a47a18f591a3232bc03180810106059402f80171ea63d7c6dd80d11eb5022601d80551dc1020602280510a1e002c0bc80c9027101ee028803b00aa016c15280091e863d64770868f01ae346413380811eb601ec0418dba8103015401d8ee101ae09c4028850f054a3d0c0318f5300b6002c0bc801100f2031c0b58dbb06663d7464891d480ab05540728da70cf230e433c805100160154a0f8f7d08be3a6a02dc05b008a3cea02dc04500a2016c1528f3280b719e4022867b1dba3cd4a02800f80a2143c00740518076014404080ad01aa03ec07e86790016011c072867d18723dec071829d19a6035c1338019001605e400682651c3a0c0c083805b0f721ed4417879b22da02247bc81a51969038e06b82670032002c0da8d37056203ac10980e3083604ac1b84101987a001c61840fd80a234a404040fb80a249b404040d580a2275404040ad80a204bc040c003008a3cd409880031b7602040018ee11e860394003800900063d6c17280ad1eae30cc06a82670052093a06ac003000e3d6c172800b002219dc12b8f5d06061ba413286cb0ce902b60018f571d2a002c86d8c330cee062c7ae8caf0f1e0f8a040c1310006002c0bc800907f6020417082e51dc23d6c12890db0dc63d5c1338c3308a6132c0da843f00c214bc0a487170bb624c2040c0031dc20edc00180091eae3a541fd8131001605e402280e51a3216b422981b50316046421f8caf0a7625347ad935104aa069402480b304262502028c0d51dca02b40c8813b24ea020402883a481af0024233407980f20c8a06ac399010211240fa800f912209bc072800b02f2044415080ad0aba003c17d80bf828e0292056c00b02f2011409c40a1839a16fc2174081808a3ce203dc00b05ca095a02ec433217d00a612182630fc60982005c03b00ba00a400581351dc900a601d807b001606ac02280290076002c02e807b01423bd40968da31cfe12bc33b8c251dee00640c7803701a900a601d805d0142002c096802901020c9c77440818076002c03d80a100520d2c77180ad008a01d40088ee7158e19dc776909d00123b9c33b8eed0d3602442f08bd11dde0a4c04082e104b63baa056c00b278d00a601d800b1cfa011403d80ad00ea00ec00580291dc502be3fd87fd072900a6005803b00ba04b401480a10bc201ec0578d1b068a308a057d14309c2068c06b40a180760282056c00100f5028600581d480f702840058ee70cf201ea050c68100f5020629c885080f7315c005c05d015e01ec040800b1eb20a24171400b80ba02bc04081351eaa028405f800b00ba04d40568063249a02bc03d808101f604b400483551d2a3d4c2318c3281f707f47ac40a1815a01740968045017e03ec199828b0952028207dc05d010202bc07d8ae3180d03ee02e8273001a0a7497881a101f902fe040807b015e3d62040c07b015a0174448826f04e2099c0b38433030a3aac9a08081015230ec69c819b196d01ee05f805d0012047c03d813527e6) (ReplayFast.packedGroup 6 0x8c10b8191003e135c77580bb04ea3bbc3be806500060dec0fb8ceb1dba39f4774836d02a1008e0c88531003f000c13a800d20ca07f4024847900f2133c01180550b3a232c00f80651b1601643c48003004e0dec3be81f7056a082408a8aaf15622aa43af871d1fb101660018c7d012e0eb202ac3db20ca11e403c814b04ea04ac02a802924ee067c05f404984ea22440ce80a503f6012402c85950652022202cc00d1122059c03b84db01de41940a5803300aa00a402c811920e6033a02cc169017243aa02ac033218e02dc06a4047808e0154002d20b008600441ed807100620bc400283b680ab01549ab800316b6011c02c805f899a2f0a02cc03b278e178476f8531030e0bb46508e1b020e346c9e9880102ba2d3a023c04700aa064410b853080ab10446d04047803e010e6e08677009a371a00fc0350296482c03882f11cd2094c06a83a101d60292003c0031b7e06447724005a1b60152001c09f00060f640038005003e4372001c00307b1009e6b58fd4803f007c105810c803f007c21586f105020c7c18a838106fe0fb413f916301f649fc0ed401f85020c7c18a82ef05b10056081810501261522001c00304fe001c00a401d87ae026200ac0271e69001e036808c800b027c05086e9058600140168003002a021c003866d003e0e5c139810f2472098c9a8802905f60cac00e8142803f021c04f82c3000a028400a80070dd219b47a440078dd200b41fc8043000e052c071806b0cea15143c781b707c61284337801e808703941cb80728047029409e401fa44e142c5a081bb04f20c6a00ec1c5004601fc06b815f03c100561fc8027000a0324454801d002a027c0508027000a00b4048801f0cf23d24021814b00de3de461c809d1b81007e22c8026803b00541fc8027000a032402c80672085005604a80a10dd20fe401380050192024402388a90cf2017c7b181271eed0016013801d1b5e001404f82c3004e007400a801f002e378a00fc2732472098c3549216803b001403d801f013e00740a580b0803b001401380a700de19e400e83071909007600e801717e1029e002809f072e029a002c005012b123c0504005800a009c33c8f6302a6369a002c0050122009c02380950f3a21ac03d809f0162001c01a814b059a49bc24086791ef23df461c8da7013a07740378d908163410c0134005800a009c0488047012a19e403d867d1ec63dec37480fe800b025403d809f01ca02843748027019a02440238679000a402c0628fa51eed02866d38026812b027c04a80690449025603d808b23da009a043c679004d01ee88b80278006009c657805f00f5019e04a802d0932019c05892270252142c27e80cb0bf901ee013809f0122000c043807b195e3d0c0728c330006001c7ad802d013a36ec03783b6813b000c17284890a5e0edc37480e2810f000c1fc8caf1ea603241ff407b80063d4c03d80e5013d01ee013809f01220b0c00183f9072e32bc0648d31059a000c7af8e950412240201fc2950532050a013c2cd00f6026c00180271ea6324401f8c33002e1e743fd87a310623d7c04882c31d2a08240c0842d238e36ec0378f5c807f01ec00180271ea63d7c04f8e950bca055c01f407b8006009c7a98f5f013e0244161803918663a5410485e5045a00fe0a58f42804f000c048807b007e00e46988027186501ee001809f00f6021c0348d3080f7000c04d809d02fe1e743fd87a310623d0c04882c31d2a082406991c705c23d7437480cd1eb23fcc29780a10b9a07ac0f481ef00f636ea04ec0030136027c16180071eb60c34104814b1866027400b92d71b75009e01380bc813f055409a409d806a02c42a8842900ce0d640784091991e000c71a408d85ae058c0d6407383323772021c00707f200ec021813900e63b8c74b92592296049413382211b7a3d1471b8c3528463d8a039c09d008600ec04f89d5012204e400386f507f202d4978925922960b3418180c901b201cc04681010d66047a046c091011a031409b80471339027e09c809d00861b8c00383f91c0e3a4c6c880b5008e008474e80c9024203f2046c11b042a2ffc5f38c0f011a2f12039c27f00e5027601d80031dc20274021800700060fe492c80c9030230ca04ec0031ea5010e001809d1ea602740038003136a044c05a82cd01ca0434104809f008602cc06f8f5f1d2a036448040df8dc6001c0018e531cc6037c07e4113826a027601d809d13aa26d40038003016a0b34072810d013e010c06c80b30f3a21ac33c811308623a6a089c6e3000e3d4407e8f82813b1b8c04e803b1dc634cc74b8e37059a084c072810d06f6027c7b58c3502263cdc6de836d036a24fa09cc2cd013d04de001826a826b0f440018ee080c70c7c03140eb863e03aa099c3190652050a098c27126a2092a08fc03d0f3e20bc33c82cb1f21015602a8003023d04be02a811e813b4af4497809c825b1784096914f084644ea096c425059104ae1f980350025049e04780fc811b0db41a3400980120232092c0090329048e004813e823f0024230406b801201aa08cc00922a9044e00481c881570024055402b801200aa085c0090351041e004827681ff002414f40fd80120e2a039c00900e503ee00482c081e3002407840ef80120f2a075c009047503a600487d6804b002401240e380120ae2070c0092521)) (q (ReplayFast.packedGroup 6 0x42747aa8069001a4eb47a98caf1c6a082474a803906c100a60018f550a6e0b145b98d31275a38d200ac0e500150046007800b000e008400c8f43029630ca007c00300160b0c002800f002206cc00a8dbf1b7a2fb4017860519ca023c1a285e1005100be00180051b7e0fd44488167025600ac1c28023010a00bc84e86831b9100be0028039006e337c67682ab01e900ae0798258805300146ca8ce117d2366421f8345006e19dc8d385df1b3a11f46cf81e31b35005616180110366001406c801107ea005484e8023800a306a00ac00300160044448800502ce0e1416181b3001e36fc6de8dc91b8209f42ef8677001a371c6728d9102160db40578b4f1b01004600380051b75003e003800503e5002e01d800f1dbe000c00a8eef178600440108ee5003e14dc0c48ee3107e0214016800a803f000c7728ca10002061a00acbc303123b8c00a801f004605040078005058601d403e8c23194200b40638d1b006e1c2c73e4023801e3b7a00fc003001e00145e191151b5500560018ee4801f001c77080110a62000c1f9909d1dde0614772800f184500460028da0801f000477180090032008a004c45b057a26a401780c6800f001c01e86810cf210640028009001e2f0c1db8dc1009a00641928f3b0f4e1e7c7a488bd07e642747be80111ef214e417292d70e022822008d09d1efa013479d86df00823a6a007c009000e1a0433c841917860edc0078f63011e11b469b81a5001a4eb47bc8f4901ce38ea007c06905623a6a004c0031439001e33c8c3901ca0552002c015000a00ac00390dd0009001e0028679000e3d2400286790cfa00a400f801500620e5c004800f08b602f41128048801f000c004801f000a19e462c8009003e00541cb80050cf2003c0968c528013007c00a8397001e001433c803d00660ee47b1800f0066001401e801f002a0e5c33c8011006202f469b8009076e27447be403380062874002c003006200cc05e800f0052007c008800702fe3d546198d31000a00dc79a80091ebe27441db40338006003c014801f0022001c0198caf1eaa30cc7a185e1044e10fc7ab403380223d4a007c0111d2a000c33c8ec9002a007c01983970cfa19e40188029007e003c024803d008a015c3ce879b0f4e1efc3da841d00b201546d340598062359c6688fe502120bfc0554055802a007c01983970cf200c4014803f00ae0fdc34b816b1d9d01260018c5f18b2314c02b869707ee05ac62e400f800600c40148679007e00cc00f8f6d001e30e2022c031005219e401f8033003e0114024847f065901260018031005219e401f8033003e2f340078cd4808b00c405e8e96807f11b406d8d37017a3d8a019c011000e3ab40038a44800b005409d8007000900ae1ed8da6805300a413a82e3002900a600f802900620f9417d81ff01a900a600a802907c6005417b82d880530054014802b007e00c41ef801f01aa00cc12980b7015100ce00a8029005619cc4be8063006500ae331803104aa0bfc2ac83dd01d20344339805a8053005401480e1005602941df8014807f0bc4019c003002200cc01f8f35009201147aa404980223a52022c0ed1c6900fe00f86791e7638ec001803f1d9230740738ece807f000c0768f6c8067001c8218011000e3d0a015c01504c200540038031005206e401582f701c200cc1dd82d88067005414d83f08057000c05188b5010500a600f811d0029007e07280148023005400881b305e2436a00ec01d054d006e24986291a9600dc62340118006005400d8029072e004465a8f6d1872041c0158e9b1a6e2d947b140118052001c00a801b0cee000c1cb80ef010a181400886291d5630fc65d8f731a7a095421f8037088e3e12008c0030022007c7a08e411ee603b4750401fa2c6044401383dd01c2007a014c01b002a001c0278cad0c5204440708027a2c60c6c0a74011800600c4905801100e20bc4097401f828a00c400f80490285007e1f2828d0261007601c849a8037000400a80070c0a026c04c80ee802f319c88a8c68802b00ec001801500be04ec77280171dc6061c02384af1942308c083801b1cfa2d9468d40178002017a00ac03b1dbe001e00a80070296064477080c3000d005620c80070296009a003c015076e007c003801d20ca00cc00b8eaf19a605140a182fb02b64eb406a401d8abe0114091401780061e3400a801f07e60074014803f015a115c332850309fa427400b8697047100fe014801f000e00cc02a83dd007d0156832814500920fc2014c00720ca007c019832b065e0514014804985f60122014c00706560f6c18d80a5033e00a4734403f8182119a00ec78d244e10542ab80dd003e005e04c812a802b001c00f80ef0002005404c81670886136c448803319a64f741738629014a12141018118802b001c448826f02ce110c26d80ef0066005400b84df057e03e424284f704ca189c08c808105f604ca00ac0030002001c0b3844309b62244077801f0066222400a859b03061214875862701020bec00e80a4802b001c444816708862244832801f0066045c2ca8017002a00fc14c82fb028a01260ad80d4802f0004077801f0131001e0038001004d001e0c88531004e0644771801f057a001c1f98c231942005c84e8eef0047008c341402783222f0a011c03700720582003c13b000d007e1f98023213a) (q (ReplayFast.packedGroup 5 0x3c01185370042004c042803b00323a847b48d3d168a3f9c16280e5002d003e002800300121c6c026801100ea3a4400e8db700360a3c9e9400d800e000400483fb0c0a0fd404c8012800f00140048007001a003c01d802d003d003e0078007001a000c004802d004e19dc00e845b005211fc04591ab0a6e011c6db40298b860134655401d800e003400e804d0971009e003800d000600246e08cb50a6e050425d400f800e00340018009001e004429b802d0b860504111401d800e00340008f688007000c7b68003003a000c0134009800600247b68003001200a400ec01d1e7100a60018009004f00ec0df401d80224fca00ccee71ef601340088f3a801300ec003800d000a000400e8677005e06140049357186a36f47b48b5700510026003800d030a0fd4002802700163684004853118463b74176909d0032386c19c8eee804f001c0068185006a00ac09580850062009c00780111a7a30fc01b801907863a82018c007001a001402680f7048a010c61f8037070e3e22013c007001a00ac0028db7185e3d045ab8026805f00ec76f804f009a0044799401d800e00340008f63003a3d240c28c38803b00ec003800d07ea001400e8f491dce37047be8051233e0064825909d1a6e3de479d82371ef50076025803b000e003400285df003a3b7c06c860500a500762ef8ee70056370469b801906890056003800d801a00ec770804d180d00360068f3480230014005800d16ae004401586048023000c00a8011001a003c0058029003a38e47a391931122059c133805c805300041598e371122059c09582670866021485f401d801e005400c80110016003416181b3004e00749ea8e92804f00641fa889102ce04ac84e82670866021485f8e43048233da00ac0030022002c0068027058606cc00083f5001e001461a8c31186e2f5c448816705424734047909d175e0e1462082ab0bbe09a4263825d050e129c10280ce8023000c161800d03660004005800f004218a400a8011186a30dc5eb826909550056001800f004200347b18d371eda130425540118006002c00683fb0c52009c1ee8001001e0014008853708ca38e47b08255055a32ca008c003001600343148001002238e47b08d35011e2dca008c003001e008421f840710b240a400582c3001a06cc1fd862902220004002938f0a2a15b421785b3263a159c2e387850afa06d4030868912c10036007800b0586001c00880e5076e3d5c619800d27d234c2006c0031eaa452c9d6800d04ce38d47008f4280230edc001800f00160b0c0038f551eae004400a8c3300523d0c1f9909d1ebe0034698803704023a52006c00307e6) (ReplayFast.packedGroup 2 0x2a00140038003001200ec006800b1b423b7401080251dd600047718b451cf9003600383f500260214001800907f61814000800d001e008c29b80110cee34dc7b18e9b27624f4c14780370fb900460018009000e0fec302800107ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31723 : (runProg 6 (evenMask 217) (s31723,get4 s31723 0) p31723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h77 h82 h85 h114 h116 h119 h127
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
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
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s31723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,Z7847,(R u1 Z3 1)⟩,⟨Z715,Z5269,Z715,Z715⟩,⟨(R (R Z1733 u33 33) u50 50),Z6769,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2348,Z7290,Z2348,Z2348⟩⟩,⟨⟨(R Z191 u67 67),Z3697,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1121 u18 18),Z5685,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1934,(R (R Z6905 u21 21) u85 85),Z1934,Z1934⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7413 u77 77),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z349 u67 67),Z4746,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1356,Z6034,Z1356,Z1356⟩,⟨(R u112 Z2065 112),Z7061,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7595,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z521,Z5070,Z521,Z521⟩,⟨(R u32 Z1520 32),(R (R Z6461 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2218,(R (R Z7176 u21 21) u85 85),Z2218,Z2218⟩,⟨(R Z3208 u128 128),(R (R Z7680 u21 21) u85 85),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z747,Z5374,Z747,Z747⟩,⟨(R u51 Z1782 51),(R Z6790 u77 77),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2386 112),Z7323,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z259,Z3759,Z259,Z259⟩,⟨(R u32 Z1203 32),Z5733,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1963,(R (R Z6959 u21 21) u85 85),Z1963,Z1963⟩,⟨Z2754,(R (R (R Z7432 u21 21) u77 77) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z391,Z4854,Z391,Z391⟩,⟨Z1398,Z6142,Z1398,Z1398⟩,⟨Z2125,Z7098,Z2125,Z2125⟩,⟨(R u127 Z3026 127),Z7617,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z550,Z5133,Z550,Z550⟩,⟨(R u96 Z1559 96),Z6558,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2241,(R (R Z7215 u21 21) u85 85),Z2241,Z2241⟩,⟨Z3324,Z7709,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5600,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,(R (R Z6828 u21 21) u85 85),Z1840,Z1840⟩,⟨(R u112 Z2432 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5798,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1998 u55 55),(R Z6986 u116 116),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2786 u114 114),(R Z7460 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨(R u32 Z1420 32),Z6226,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2159,Z7118,Z2159,Z2159⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7641 u21 21) u85 85),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z595,Z5172,Z595,Z595⟩,⟨(R u96 Z1606 96),Z6713,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7232 u21 21) u85 85) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3380,Z7752,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3651,Z165,Z165⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5633,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6873 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2476 112),(R Z7364 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨Z1307,Z5869,Z1307,Z1307⟩,⟨(R u119 Z2022 119),(R Z7038 u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2924 113),(R (R Z7569 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z498,Z5039,Z498,Z498⟩,⟨(R u96 Z1458 96),(R Z6329 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2183,Z7143,Z2183,Z2183⟩,⟨Z3165,(R (R Z7660 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z634,Z5240,Z634,Z634⟩,⟨(R u96 Z1645 96),Z6741,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2313,Z7257,Z2313,Z2313⟩,⟨Z3424,Z7801,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u77 77),Z5287,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6773 u116 116),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2352 48),(R Z7296 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u1 Z199 1),Z3704,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 Z1139 82),Z5700,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1945,Z6915,Z1945,Z1945⟩,⟨(R u51 Z2637 51),(R Z7418 u77 77),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z354,Z4757,Z354,Z354⟩,⟨Z1376,(R (R Z6054 u21 21) u85 85),Z1376,Z1376⟩,⟨(R u112 Z2073 112),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,Z7603,Z2984,Z2984⟩⟩,⟨⟨Z531,Z5083,Z531,Z531⟩,⟨(R u32 Z1531 32),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2227,Z7183,Z2227,Z2227⟩,⟨(R u127 (R u119 Z3252 119) 127),(R (R Z7687 u21 21) u85 85),(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z772 u77 77),Z5380,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1796,(R Z6812 u116 116),Z1796,Z1796⟩,⟨(R u112 Z2390 112),Z7327,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z268,Z3763,Z268,Z268⟩,⟨(R u32 Z1215 32),Z5738,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1969,Z6969,Z1969,Z1969⟩,⟨Z2764,(R (R Z7438 u77 77) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z404,Z4881,Z404,Z404⟩,⟨Z1403,Z6182,Z1403,Z1403⟩,⟨Z2133,Z7105,Z2133,Z2133⟩,⟨(R u127 Z3037 127),(R Z7622 u116 116),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z559 u67 67),Z5141,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6578 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),Z7219,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,Z7715,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z926 82),Z5605,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1851,Z6838,Z1851,Z1851⟩,⟨(R u112 Z2436 112),Z7346,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z294,Z3864,Z294,Z294⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5818,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z6991,Z2004,Z2004⟩,⟨(R u127 (R u119 Z2827 119) 127),(R (R Z7468 u77 77) u116 116),(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨Z478,Z4935,Z478,Z478⟩,⟨(R u32 Z1430 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2166,Z7125,Z2166,Z2166⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7646 u21 21) u85 85) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z613,Z5184,Z613,Z613⟩,⟨(R u32 Z1628 32),Z6718,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2286 112),(R (R Z7237 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,Z7768,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z179,Z3663,Z179,Z179⟩,⟨Z999,Z5640,Z999,Z999⟩,⟨Z1901,Z6883,Z1901,Z1901⟩,⟨(R u112 Z2481 112),Z7372,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z322,Z4056,Z322,Z322⟩,⟨(R Z1329 u18 18),Z5954,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u48 Z2032 48),Z7044,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R (R Z7573 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z5057,Z504,Z504⟩,⟨Z1478,(R (R Z6402 u21 21) u85 85),Z1478,Z1478⟩,⟨Z2187,Z7150,Z2187,Z2187⟩,⟨Z3184,(R (R Z7665 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z642,Z5247,Z642,Z642⟩,⟨(R u96 Z1650 96),(R Z6749 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2327,Z7267,Z2327,Z2327⟩,⟨Z3430,Z7809,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z724,Z5298,Z724,Z724⟩,⟨Z1760,(R Z6780 u77 77),Z1760,Z1760⟩,⟨(R u48 Z2362 48),(R (R Z7301 u77 77) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u1 Z212 1),Z3713,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5720,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1953,(R Z6926 u116 116),Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R (R (R Z7423 u21 21) u77 77) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z374,Z4773,Z374,Z374⟩,⟨Z1382,Z6102,Z1382,Z1382⟩,⟨Z2084,(R Z7075 u77 77),Z2084,Z2084⟩,⟨(R Z2993 u114 114),Z7607,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z535 u9 9),Z5104,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z6486 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2231,(R (R (R Z7190 u21 21) u77 77) u85 85),Z2231,Z2231⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7691 u116 116),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3560,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z777,Z5462,Z777,Z777⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6819 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),(R (R Z7332 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z275,Z3829,Z275,Z275⟩,⟨(R u96 Z1229 96),Z5745,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1974,(R (R Z6974 u21 21) u85 85),Z1974,Z1974⟩,⟨Z2774,(R Z7446 u77 77),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z4911,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z6193,Z1407,Z1407⟩,⟨Z2141,(R (R Z7109 u21 21) u85 85),Z2141,Z2141⟩,⟨Z3054,Z7632,Z3054,Z3054⟩⟩,⟨⟨(R Z564 u67 67),Z5145,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6630 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2255 48),Z7224,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3339,(R Z7722 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z150,Z3620,Z150,Z150⟩,⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5614,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z1866,Z6853,Z1866,Z1866⟩,⟨(R u48 Z2461 48),Z7351,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z298,Z3870,Z298,Z298⟩,⟨Z1290,Z5830,Z1290,Z1290⟩,⟨Z2014,(R Z7010 u116 116),Z2014,Z2014⟩,⟨Z2859,(R (R Z7477 u77 77) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R Z483 u9 9),Z4986,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1444 96),(R Z6298 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2171,Z7129,Z2171,Z2171⟩,⟨(R u127 Z3134 127),(R (R Z7651 u21 21) u85 85),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z620,Z5211,Z620,Z620⟩,⟨(R u32 Z1633 32),Z6731,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2302,(R Z7242 u116 116),Z2302,Z2302⟩,⟨Z3399,Z7779,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z183,Z3670,Z183,Z183⟩,⟨(R u82 Z1017 82),Z5648,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1918,Z6891,Z1918,Z1918⟩,⟨(R u113 Z2515 113),Z7381,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z4212,Z334,Z334⟩,⟨(R u82 Z1341 82),(R (R Z5981 u21 21) u85 85),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨(R u48 Z2041 48),Z7050,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),Z7578,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z508,Z5062,Z508,Z508⟩,⟨Z1505,Z6442,Z1505,Z1505⟩,⟨Z2204,Z7156,Z2204,Z2204⟩,⟨Z3192,(R (R Z7670 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z676,Z5258,Z676,Z676⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6758 u116 116),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2335,Z7273,Z2335,Z2335⟩,⟨Z3436,(R Z7818 u116 116),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3509,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z738,Z5310,Z738,Z738⟩,⟨Z1765,(R Z6785 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2376 112),(R Z7306 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3722,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1191,Z5728,Z1191,Z1191⟩,⟨Z1957,(R (R (R Z6934 u21 21) u77 77) u85 85),Z1957,Z1957⟩,⟨(R u113 Z2724 113),(R (R (R Z7427 u21 21) u77 77) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z380,Z4780,Z380,Z380⟩,⟨Z1394,(R (R Z6122 u21 21) u85 85),Z1394,Z1394⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7081 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z7612 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z542,Z5120,Z542,Z542⟩,⟨(R u96 Z1549 96),Z6534,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2236,(R (R Z7196 u77 77) u116 116),Z2236,Z2236⟩,⟨Z3317,Z7698,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5590,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1825,(R (R (R Z6823 u21 21) u85 85) u116 116),Z1825,Z1825⟩,⟨(R u112 Z2428 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z282,Z3842,Z282,Z282⟩,⟨(R u96 Z1241 96),Z5771,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1981,(R (R Z6979 u21 21) u85 85),Z1981,Z1981⟩,⟨(R Z2781 u114 114),(R Z7452 u77 77),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z455 u77 77),Z4916,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1411,Z6206,Z1411,Z1411⟩,⟨Z2146,(R (R Z7113 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3082,(R (R Z7636 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z588,Z5160,Z588,Z588⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6666 u116 116),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2269 112),(R (R Z7228 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3355,Z7741,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z159,Z159⟩,⟨(R u51 Z956 51),Z5627,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1870 u116 116),(R Z6863 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2471 48),Z7357,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z304,Z3875,Z304,Z304⟩,⟨(R Z1302 u81 81),Z5844,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2018,(R Z7026 u116 116),Z2018,Z2018⟩,⟨(R u119 Z2869 119),(R Z7482 u77 77),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z492,Z5008,Z492,Z492⟩,⟨(R u96 Z1451 96),(R Z6314 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2178,Z7136,Z2178,Z2178⟩,⟨(R u127 Z3147 127),(R (R Z7655 u21 21) u85 85),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z627,Z5228,Z627,Z627⟩,⟨(R u32 Z1640 32),Z6737,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2307,Z7247,Z2307,Z2307⟩,⟨Z3417,Z7789,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z187,Z3680,Z187,Z187⟩,⟨(R u82 Z1029 82),Z5659,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1923,Z6898,Z1923,Z1923⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7390,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z342,Z4733,Z342,Z342⟩,⟨(R u82 Z1348 82),(R Z6006 u116 116),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u48 Z2050 48),Z7057,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7587,Z2959,Z2959⟩⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z6453 u21 21) u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2211,Z7165,Z2211,Z2211⟩,⟨Z3204,(R (R (R Z7675 u21 21) u85 85) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z680,Z5263,Z680,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6764 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2344 u77 77),(R Z7282 u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3443,(R Z7835 u116 116),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z716,Z5272,Z716,Z716⟩,⟨(R Z1734 u33 33),Z6770,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2349 48),Z7291,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R Z192 u67 67),Z3699,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u82 Z1133 82),Z5688,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1937,Z6910,Z1937,Z1937⟩,⟨(R u51 Z2633 51),(R Z7414 u77 77),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R Z351 u67 67),Z4748,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1360,(R Z6042 u77 77),Z1360,Z1360⟩,⟨(R u112 Z2067 112),(R Z7062 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2975,Z7596,Z2975,Z2975⟩⟩,⟨⟨Z522,Z5071,Z522,Z522⟩,⟨(R u32 Z1521 32),(R (R Z6462 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2223,Z7178,Z2223,Z2223⟩,⟨(R Z3210 u128 128),(R (R Z7681 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z748,Z5377,Z748,Z748⟩,⟨(R u51 Z1784 51),(R (R Z6806 u21 21) u85 85),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2387 112),Z7324,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z261,Z3760,Z261,Z261⟩,⟨(R u32 Z1209 32),Z5734,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1966,Z6960,Z1966,Z1966⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z7433 u21 21) u77 77) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z4855,Z392,Z392⟩,⟨Z1400,(R Z6146 u116 116),Z1400,Z1400⟩,⟨Z2128,(R Z7101 u116 116),Z2128,Z2128⟩,⟨(R u127 Z3031 127),(R Z7618 u116 116),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z551,Z5138,Z551,Z551⟩,⟨(R u96 Z1560 96),Z6562,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2242,Z7216,Z2242,Z2242⟩,⟨Z3325,Z7710,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z920 82),Z5601,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1845,Z6829,Z1845,Z1845⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7342 u21 21) u85 85),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨Z291,Z3860,Z291,Z291⟩,⟨Z1254,Z5799,Z1254,Z1254⟩,⟨Z1999,Z6987,Z1999,Z1999⟩,⟨(R u127 (R u119 Z2821 119) 127),(R (R Z7462 u77 77) u116 116),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z473,Z4930,Z473,Z473⟩,⟨(R u32 Z1424 32),Z6230,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2162,Z7119,Z2162,Z2162⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R Z7643 u21 21) u85 85),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z600,Z5173,Z600,Z600⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6714,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2280 112),(R (R Z7233 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3384,Z7753,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z166,Z3654,Z166,Z166⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5634,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6875,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),Z7365,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z310,Z3881,Z310,Z310⟩,⟨Z1311,Z5879,Z1311,Z1311⟩,⟨(R u119 Z2023 119),Z7040,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2927 113),(R (R Z7570 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z500,Z5042,Z500,Z500⟩,⟨Z1466,(R Z6342 u77 77),Z1466,Z1466⟩,⟨Z2184,Z7144,Z2184,Z2184⟩,⟨Z3167,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z638,Z5242,Z638,Z638⟩,⟨(R u96 Z1646 96),(R Z6742 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2314,Z7260,Z2314,Z2314⟩,⟨Z3425,(R Z7803 u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z720 u77 77),Z5292,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1749,Z6776,Z1749,Z1749⟩,⟨(R u48 Z2359 48),(R Z7297 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1140 82),Z5705,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1948,(R (R Z6920 u21 21) u85 85),Z1948,Z1948⟩,⟨Z2645,(R Z7420 u77 77),Z2645,Z2645⟩⟩,⟨⟨Z359,Z4761,Z359,Z359⟩,⟨Z1379,Z6074,Z1379,Z1379⟩,⟨(R u112 Z2074 112),(R Z7071 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z7604,Z2985,Z2985⟩⟩,⟨⟨Z532,Z5091,Z532,Z532⟩,⟨(R u32 Z1532 32),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2228,Z7185,Z2228,Z2228⟩,⟨(R u127 Z3253 127),Z7688,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z773 u77 77),Z5409,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1812 u115 115),Z6816,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2401,Z7329,Z2401,Z2401⟩⟩,⟨⟨Z269,Z3764,Z269,Z269⟩,⟨(R u32 Z1216 32),Z5739,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1970,(R (R Z6971 u21 21) u85 85),Z1970,Z1970⟩,⟨Z2768,(R Z7442 u77 77),Z2768,Z2768⟩⟩,⟨⟨Z405,Z4904,Z405,Z405⟩,⟨Z1404,(R (R Z6185 u21 21) u85 85),Z1404,Z1404⟩,⟨Z2134,Z7106,Z2134,Z2134⟩,⟨(R u127 Z3038 127),Z7625,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z560 u67 67),Z5142,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1575 32),Z6590,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),Z7220,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,Z7716,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R u82 (R Z930 u81 81) 82),Z5606,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1853,Z6840,Z1853,Z1853⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7347 u116 116),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨Z295,Z3866,Z295,Z295⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5820,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z6993,Z2007,Z2007⟩,⟨(R u127 (R u119 Z2828 119) 127),(R Z7469 u77 77),(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R Z480 u9 9),Z4942,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1431 32),Z6266,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,Z7126,Z2167,Z2167⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R Z7647 u21 21) u85 85),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z614,Z5185,Z614,Z614⟩,⟨(R u32 Z1629 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2287 112),Z7238,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,Z7769,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z180,Z3665,Z180,Z180⟩,⟨(R Z1010 u18 18),Z5644,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1905,Z6888,Z1905,Z1905⟩,⟨(R u112 Z2483 112),Z7375,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z325,Z4124,Z325,Z325⟩,⟨(R Z1332 u18 18),Z5958,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R u48 Z2035 48),Z7046,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2934 113),(R (R Z7575 u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z5058,Z505,Z505⟩,⟨Z1482,Z6418,Z1482,Z1482⟩,⟨Z2188,Z7151,Z2188,Z2188⟩,⟨Z3189,(R (R Z7666 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨(R Z643 u9 9),Z5250,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1652 96),Z6751,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2329,Z7269,Z2329,Z2329⟩,⟨Z3432,Z7810,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3467,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z735,Z5303,Z735,Z735⟩,⟨(R Z1761 u114 114),(R (R (R Z6781 u21 21) u77 77) u85 85),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2363 48),(R Z7302 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u55 55),Z5721,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1954,Z6927,Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z377,Z4774,Z377,Z377⟩,⟨Z1385,(R Z6110 u77 77),Z1385,Z1385⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7076 u77 77) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2994 u114 114),Z7609,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),Z5108,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1546 96),(R (R Z6489 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2232,(R Z7191 u77 77),Z2232,Z2232⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7694,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5537,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,(R (R Z6820 u21 21) u85 85),Z1818,Z1818⟩,⟨(R u48 Z2406 48),(R (R Z7333 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z276,Z3830,Z276,Z276⟩,⟨(R u96 Z1232 96),Z5747,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1976,(R (R Z6975 u21 21) u85 85),Z1976,Z1976⟩,⟨Z2775,(R (R Z7447 u77 77) u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z4913,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z6194,Z1408,Z1408⟩,⟨Z2143,(R (R Z7110 u21 21) u85 85),Z2143,Z2143⟩,⟨Z3075,(R (R Z7633 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u96 Z1599 96),Z6634,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),Z7225,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,Z7725,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3632,Z152,Z152⟩,⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5617,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R Z1867 u116 116),(R Z6857 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u48 Z2462 48),Z7353,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z299,Z3871,Z299,Z299⟩,⟨Z1292,Z5832,Z1292,Z1292⟩,⟨(R u119 Z2015 119),Z7013,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2864 u55 55),(R (R Z7478 u77 77) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z484 u9 9),Z5002,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1445 96),(R (R (R Z6301 u21 21) u77 77) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2172,(R Z7131 u116 116),Z2172,Z2172⟩,⟨(R u127 Z3143 127),(R (R Z7652 u21 21) u85 85),(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨Z621,Z5217,Z621,Z621⟩,⟨(R u32 Z1636 32),Z6732,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2304,Z7243,Z2304,Z2304⟩,⟨Z3412,Z7781,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z184,Z3672,Z184,Z184⟩,⟨(R u82 Z1018 82),Z5650,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1919,Z6892,Z1919,Z1919⟩,⟨(R u113 Z2518 113),(R Z7383 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z4236,Z335,Z335⟩,⟨(R u82 Z1342 82),(R (R Z5982 u21 21) u85 85),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u48 Z2044 48),Z7051,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2942,Z7581,Z2942,Z2942⟩⟩,⟨⟨Z509,Z5063,Z509,Z509⟩,⟨(R (R Z1513 u77 77) u85 85),Z6446,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2205,(R Z7158 u116 116),Z2205,Z2205⟩,⟨Z3193,(R (R Z7671 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z677,Z5260,Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6759,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2338,(R Z7278 u116 116),Z2338,Z2338⟩,⟨Z3437,(R Z7821 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z739,Z5330,Z739,Z739⟩,⟨Z1770,(R Z6786 u77 77),Z1770,Z1770⟩,⟨(R u112 Z2377 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5729,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1958,(R (R Z6940 u77 77) u116 116),Z1958,Z1958⟩,⟨Z2734,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z383,Z4789,Z383,Z383⟩,⟨Z1395,Z6126,Z1395,Z1395⟩,⟨Z2110,(R (R Z7095 u21 21) u85 85),Z2110,Z2110⟩,⟨Z2999,Z7613,Z2999,Z2999⟩⟩,⟨⟨Z544,Z5122,Z544,Z544⟩,⟨(R u96 Z1556 96),Z6541,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2238,(R Z7197 u77 77),Z2238,Z2238⟩,⟨Z3319,Z7702,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5591,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1827,(R (R Z6824 u21 21) u85 85),Z1827,Z1827⟩,⟨(R u112 Z2429 112),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z283,Z3848,Z283,Z283⟩,⟨(R u96 Z1242 96),Z5772,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1988,(R (R Z6980 u21 21) u85 85),Z1988,Z1988⟩,⟨(R Z2782 u114 114),(R Z7453 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z459,Z4918,Z459,Z459⟩,⟨Z1412,(R Z6210 u116 116),Z1412,Z1412⟩,⟨Z2156,(R (R Z7115 u21 21) u85 85),Z2156,Z2156⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R (R Z7637 u21 21) u85 85) u116 116),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨Z590,Z5167,Z590,Z590⟩,⟨(R u96 Z1603 96),(R Z6670 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2273 112),(R (R Z7229 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3359,(R Z7742 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3639,Z162,Z162⟩,⟨(R Z957 u17 17),Z5628,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1871,Z6864,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z7359,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z305,Z3876,Z305,Z305⟩,⟨(R Z1304 u81 81),Z5845,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u119 Z2019 119),Z7028,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2870 119),(R Z7487 u77 77),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z495,Z5022,Z495,Z495⟩,⟨(R u96 Z1452 96),(R Z6318 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,Z7137,Z2179,Z2179⟩,⟨Z3156,(R (R Z7657 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z628,Z5230,Z628,Z628⟩,⟨(R u32 Z1642 32),Z6738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2310,Z7249,Z2310,Z2310⟩,⟨Z3418,Z7794,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3683,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1040 u116 116),Z5661,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1924,Z6899,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7391,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z346,Z4734,Z346,Z346⟩,⟨(R u82 Z1350 82),Z6018,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u112 Z2058 112),Z7058,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7590,Z2962,Z2962⟩⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨(R (R Z1517 u77 77) u85 85),(R (R Z6454 u21 21) u85 85),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2212,Z7172,Z2212,Z2212⟩,⟨(R Z3205 u128 128),(R (R (R Z7676 u21 21) u85 85) u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z695,Z5264,Z695,Z695⟩,⟨Z1712,Z6766,Z1712,Z1712⟩,⟨(R Z2345 u77 77),Z7284,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3445,(R Z7836 u116 116),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3452,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z717,Z5273,Z717,Z717⟩,⟨(R (R Z1735 u33 33) u50 50),Z6771,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2350 48),(R Z7294 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z194,Z3701,Z194,Z194⟩,⟨(R u82 Z1134 82),Z5690,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1942,(R Z6911 u116 116),Z1942,Z1942⟩,⟨(R u51 Z2634 51),(R Z7416 u77 77),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R Z352 u67 67),Z4751,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1374,Z6050,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z7066,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,Z7597,Z2978,Z2978⟩⟩,⟨⟨Z529,Z5077,Z529,Z529⟩,⟨(R u32 Z1522 32),(R (R Z6465 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2224,Z7180,Z2224,Z2224⟩,⟨(R u127 (R u119 Z3248 119) 127),(R (R Z7685 u21 21) u85 85),(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z749,Z5378,Z749,Z749⟩,⟨(R u51 Z1785 51),Z6807,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2388 112),Z7325,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z262,Z3761,Z262,Z262⟩,⟨(R u32 Z1210 32),Z5735,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1967,(R Z6965 u116 116),Z1967,Z1967⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7434 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z400,Z4860,Z400,Z400⟩,⟨Z1401,Z6158,Z1401,Z1401⟩,⟨Z2130,Z7102,Z2130,Z2130⟩,⟨(R u127 Z3032 127),(R Z7620 u116 116),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z554,Z5139,Z554,Z554⟩,⟨(R u96 Z1561 96),Z6570,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2243 48),Z7217,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3326,Z7711,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u82 Z921 82),Z5603,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1846,(R Z6833 u116 116),Z1846,Z1846⟩,⟨(R u112 Z2434 112),Z7344,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨Z1255,Z5807,Z1255,Z1255⟩,⟨(R Z2001 u55 55),Z6989,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u127 (R u119 Z2822 119) 127),(R Z7463 u77 77),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z475,Z4932,Z475,Z475⟩,⟨(R u32 Z1425 32),Z6242,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z7120,Z2164,Z2164⟩,⟨Z3105,(R (R Z7644 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z605,Z5178,Z605,Z605⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6715,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2281 112),(R (R Z7235 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3385,(R Z7758 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z167,Z3656,Z167,Z167⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5635,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6877,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z7368,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z315,Z3976,Z315,Z315⟩,⟨Z1317,Z5883,Z1317,Z1317⟩,⟨Z2025,(R (R Z7041 u21 21) u85 85),Z2025,Z2025⟩,⟨(R u113 Z2928 113),(R (R Z7571 u21 21) u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z501,Z5044,Z501,Z501⟩,⟨Z1472,(R Z6346 u77 77),Z1472,Z1472⟩,⟨Z2185,Z7145,Z2185,Z2185⟩,⟨Z3181,(R (R Z7662 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z639 u9 9),Z5244,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1648 96),Z6746,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2315,Z7263,Z2315,Z2315⟩,⟨Z3427,(R Z7805 u116 116),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z721 u77 77),Z5293,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1756,Z6777,Z1756,Z1756⟩,⟨(R u48 Z2360 48),(R Z7299 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u1 Z205 1),Z3708,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1145 u85 85),Z5712,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1950,Z6924,Z1950,Z1950⟩,⟨Z2646,(R Z7421 u77 77),Z2646,Z2646⟩⟩,⟨⟨Z365,Z4763,Z365,Z365⟩,⟨Z1380,(R Z6078 u116 116),Z1380,Z1380⟩,⟨(R u112 Z2076 112),(R Z7073 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z7605,Z2988,Z2988⟩⟩,⟨⟨(R Z533 u9 9),Z5097,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z6481 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2229,Z7186,Z2229,Z2229⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7689,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3557,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z774 u77 77),Z5459,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6817,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2402 48),Z7330,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z270,Z3810,Z270,Z270⟩,⟨(R u32 Z1218 32),Z5743,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1971,(R (R Z6972 u21 21) u85 85),Z1971,Z1971⟩,⟨Z2769,(R Z7444 u77 77),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,(R (R Z6186 u21 21) u85 85),Z1405,Z1405⟩,⟨Z2135,(R (R Z7107 u21 21) u85 85),Z2135,Z2135⟩,⟨(R u127 Z3044 127),Z7630,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z562 u67 67),Z5143,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),Z6594,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2253 48),(R Z7221 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,(R Z7718 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z146,Z146⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5610,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1859,(R Z6842 u116 116),Z1859,Z1859⟩,⟨(R u48 Z2456 48),Z7348,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1283,Z5821,Z1283,Z1283⟩,⟨(R u119 Z2009 119),Z6996,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u127 (R u119 Z2833 119) 127),(R (R Z7474 u77 77) u116 116),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨(R Z481 u9 9),Z4981,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1432 32),Z6274,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2169,Z7127,Z2169,Z2169⟩,⟨(R u127 Z3132 127),(R (R Z7649 u21 21) u85 85),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z616,Z5198,Z616,Z616⟩,⟨(R u32 Z1631 32),(R Z6725 u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2295,Z7240,Z2295,Z2295⟩,⟨Z3395,Z7775,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z181,Z3666,Z181,Z181⟩,⟨(R Z1015 u18 18),Z5645,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1906,(R (R Z6889 u21 21) u85 85),Z1906,Z1906⟩,⟨(R u112 Z2485 112),(R Z7377 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z326,Z4148,Z326,Z326⟩,⟨(R Z1333 u18 18),Z5962,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u48 Z2038 48),(R Z7047 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R (R Z7576 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z506,Z5059,Z506,Z506⟩,⟨Z1485,Z6422,Z1485,Z1485⟩,⟨Z2189,(R Z7152 u116 116),Z2189,Z2189⟩,⟨Z3190,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R Z644 u9 9),Z5253,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1653 96),(R (R Z6752 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2332,Z7270,Z2332,Z2332⟩,⟨Z3433,Z7811,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨Z736,Z5304,Z736,Z736⟩,⟨(R Z1762 u114 114),(R Z6783 u77 77),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2364 48),(R Z7304 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5725,Z1180,Z1180⟩,⟨Z1955,Z6929,Z1955,Z1955⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z378,Z4777,Z378,Z378⟩,⟨Z1388,Z6118,Z1388,Z1388⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7079 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7610,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z538 u9 9),Z5110,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1547 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2233,(R Z7192 u77 77),Z2233,Z2233⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7695,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3564,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5538,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1821,(R (R Z6821 u21 21) u85 85),Z1821,Z1821⟩,⟨(R u48 Z2408 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z277,Z3831,Z277,Z277⟩,⟨(R u96 Z1235 96),Z5748,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,(R (R (R Z6976 u21 21) u85 85) u116 116),Z1977,Z1977⟩,⟨Z2776,(R Z7448 u77 77),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z4914,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z6198,Z1409,Z1409⟩,⟨Z2144,(R (R Z7111 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3077,(R (R Z7634 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z567,Z5152,Z567,Z567⟩,⟨(R u96 Z1600 96),Z6641,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),Z7226,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,Z7738,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨Z936,Z5622,Z936,Z936⟩,⟨(R Z1868 u116 116),Z6858,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u48 Z2465 48),Z7354,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1293,Z5833,Z1293,Z1293⟩,⟨Z2016,(R Z7016 u116 116),Z2016,Z2016⟩,⟨(R Z2865 u55 55),(R Z7480 u77 77),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z489,Z5005,Z489,Z489⟩,⟨(R u96 Z1446 96),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z7134,Z2176,Z2176⟩,⟨(R u127 Z3144 127),(R (R Z7653 u21 21) u85 85),(R u127 Z3144 127),(R u127 Z3144 127)⟩⟩,⟨⟨Z622,Z5224,Z622,Z622⟩,⟨(R u32 Z1637 32),Z6735,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2305,Z7245,Z2305,Z2305⟩,⟨Z3413,(R Z7784 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z185,Z3675,Z185,Z185⟩,⟨Z1021,Z5655,Z1021,Z1021⟩,⟨Z1920,(R Z6895 u116 116),Z1920,Z1920⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7385 u116 116),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z336,Z4536,Z336,Z336⟩,⟨Z1343,Z5986,Z1343,Z1343⟩,⟨(R u48 Z2045 48),Z7055,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,(R Z7582 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z510,Z5064,Z510,Z510⟩,⟨(R Z1514 u85 85),(R (R Z6449 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2208,(R Z7161 u116 116),Z2208,Z2208⟩,⟨Z3194,(R (R Z7672 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z678,Z5261,Z678,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6761,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2342,(R Z7280 u116 116),Z2342,Z2342⟩,⟨Z3439,Z7824,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3512,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z740,Z5368,Z740,Z740⟩,⟨(R u51 Z1773 51),(R (R Z6787 u77 77) u116 116),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2378 112),Z7321,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z249,Z3756,Z249,Z249⟩,⟨(R u119 Z1193 119),Z5730,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1959,(R Z6943 u77 77),Z1959,Z1959⟩,⟨Z2748,(R (R (R Z7429 u21 21) u77 77) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z385,Z4816,Z385,Z385⟩,⟨Z1396,Z6130,Z1396,Z1396⟩,⟨Z2116,Z7096,Z2116,Z2116⟩,⟨(R u51 Z3007 51),Z7615,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z545,Z5127,Z545,Z545⟩,⟨(R u96 Z1557 96),Z6549,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2239,(R Z7200 u77 77),Z2239,Z2239⟩,⟨Z3321,(R Z7706 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5595,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,(R (R Z6826 u21 21) u85 85),Z1828,Z1828⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7338 u21 21) u85 85),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨Z286,Z3849,Z286,Z286⟩,⟨(R u96 Z1244 96),Z5786,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,(R (R Z6981 u21 21) u85 85),Z1990,Z1990⟩,⟨(R Z2783 u114 114),(R Z7454 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z470,Z4924,Z470,Z470⟩,⟨(R u32 Z1414 32),Z6213,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2157,(R (R Z7116 u21 21) u85 85),Z2157,Z2157⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7638 u21 21) u85 85),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z591,Z5169,Z591,Z591⟩,⟨(R u96 Z1604 96),Z6682,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2274 112),(R (R Z7230 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3372,Z7745,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z163,Z3641,Z163,Z163⟩,⟨Z967,Z5629,Z967,Z967⟩,⟨Z1873,(R Z6871 u116 116),Z1873,Z1873⟩,⟨(R u112 Z2473 112),Z7360,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z306,Z3877,Z306,Z306⟩,⟨(R Z1305 u81 81),Z5848,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u119 Z2020 119),Z7034,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2892 u116 116) u128 128),(R (R Z7567 u21 21) u85 85),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z496,Z5033,Z496,Z496⟩,⟨(R u96 Z1456 96),(R Z6322 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2180,Z7138,Z2180,Z2180⟩,⟨Z3158,(R (R Z7658 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z632,Z5236,Z632,Z632⟩,⟨(R u96 Z1643 96),Z6739,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2311,(R Z7251 u116 116),Z2311,Z2311⟩,⟨Z3420,Z7796,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3684,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1095,Z5682,Z1095,Z1095⟩,⟨Z1930,Z6901,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R Z347 u67 67),Z4744,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u82 Z1351 82),Z6030,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2061 112),Z7059,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z7591 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z519,Z5068,Z519,Z519⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R Z6457 u21 21) u85 85),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2214,(R Z7173 u77 77),Z2214,Z2214⟩,⟨(R Z3206 u128 128),(R (R (R Z7677 u21 21) u85 85) u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z697,Z5265,Z697,Z697⟩,⟨Z1723,(R (R Z6767 u21 21) u85 85),Z1723,Z1723⟩,⟨(R Z2346 u77 77),Z7285,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3446,(R Z7840 u116 116),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u77 77),Z5280,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6772,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2351 48),(R (R (R Z7295 u21 21) u77 77) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3703,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u82 Z1138 82),Z5691,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1943,Z6912,Z1943,Z1943⟩,⟨(R u51 Z2636 51),(R (R Z7417 u77 77) u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z353,Z4755,Z353,Z353⟩,⟨Z1375,(R (R Z6053 u21 21) u85 85),Z1375,Z1375⟩,⟨(R u112 Z2071 112),(R Z7069 u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R Z7599 u116 116),Z2979,Z2979⟩⟩,⟨⟨Z530,Z5078,Z530,Z530⟩,⟨(R u32 Z1523 32),(R (R Z6466 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2226,(R Z7182 u116 116),Z2226,Z2226⟩,⟨(R u127 (R u119 Z3251 119) 127),(R (R Z7686 u21 21) u85 85),(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3542,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z771 u77 77),Z5379,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1787 u33 33),Z6808,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2389 112),(R Z7326 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z263,Z3762,Z263,Z263⟩,⟨(R u32 Z1212 32),Z5736,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1968,Z6968,Z1968,Z1968⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7436 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z403,Z4880,Z403,Z403⟩,⟨Z1402,(R Z6174 u77 77),Z1402,Z1402⟩,⟨Z2131,Z7104,Z2131,Z2131⟩,⟨Z3035,(R Z7621 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z557,Z5140,Z557,Z557⟩,⟨(R u32 Z1573 32),Z6574,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2247 48),Z7218,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3327,(R Z7712 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z923 82),Z5604,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1848,Z6837,Z1848,Z1848⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7345,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨Z293,Z3863,Z293,Z293⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5808,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2002 u55 55),Z6990,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2823 119),(R Z7465 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨(R u32 Z1426 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2165,(R Z7122 u116 116),Z2165,Z2165⟩,⟨Z3115,(R (R Z7645 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z612,Z5183,Z612,Z612⟩,⟨(R u32 Z1627 32),(R Z6716 u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2285 112),(R (R Z7236 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,Z7766,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z178,Z3661,Z178,Z178⟩,⟨Z989,Z5636,Z989,Z989⟩,⟨Z1899,Z6881,Z1899,Z1899⟩,⟨(R u112 Z2480 112),(R Z7371 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z4052,Z320,Z320⟩,⟨(R Z1328 u18 18),Z5951,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2030,Z7043,Z2030,Z2030⟩,⟨(R u113 Z2930 113),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z503,Z5048,Z503,Z503⟩,⟨Z1476,(R (R Z6401 u21 21) u85 85),Z1476,Z1476⟩,⟨Z2186,(R Z7146 u116 116),Z2186,Z2186⟩,⟨Z3182,(R (R Z7664 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z640 u9 9),Z5245,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),Z6748,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2326,(R Z7266 u116 116),Z2326,Z2326⟩,⟨Z3428,(R Z7806 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z723,Z5296,Z723,Z723⟩,⟨(R Z1759 u114 114),Z6778,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2361 48),(R Z7300 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R u1 Z207 1),Z3710,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5713,Z1148,Z1148⟩,⟨Z1951,Z6925,Z1951,Z1951⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7422 u77 77),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z372,Z4764,Z372,Z372⟩,⟨Z1381,Z6090,Z1381,Z1381⟩,⟨Z2083,(R Z7074 u77 77),Z2083,Z2083⟩,⟨Z2991,(R Z7606 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z534 u9 9),Z5100,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2230,(R Z7189 u77 77),Z2230,Z2230⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7690,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z775,Z5460,Z775,Z775⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6818 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),Z7331,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨(R u32 Z1221 32),Z5744,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1972,(R (R Z6973 u21 21) u85 85),Z1972,Z1972⟩,⟨Z2770,(R Z7445 u77 77),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4910,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z6190,Z1406,Z1406⟩,⟨Z2136,(R (R Z7108 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z3049 u115 115),Z7631,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z5144,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),(R Z6606 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2254 48),Z7222,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,(R Z7720 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z148,Z3619,Z148,Z148⟩,⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5613,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨(R Z1865 u116 116),Z6846,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u48 Z2458 48),Z7350,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z297,Z3869,Z297,Z297⟩,⟨Z1284,Z5829,Z1284,Z1284⟩,⟨Z2010,Z6999,Z2010,Z2010⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7476 u77 77) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z482 u9 9),Z4983,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1440 96),Z6290,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z7128,Z2170,Z2170⟩,⟨(R u127 Z3133 127),(R (R Z7650 u21 21) u85 85),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z617,Z5203,Z617,Z617⟩,⟨(R u32 Z1632 32),Z6729,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2300,Z7241,Z2300,Z2300⟩,⟨Z3397,(R Z7776 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z182,Z3668,Z182,Z182⟩,⟨(R u82 Z1016 82),Z5647,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1911,Z6890,Z1911,Z1911⟩,⟨(R (R u112 Z2487 112) u128 128),Z7378,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨Z328,Z4172,Z328,Z328⟩,⟨(R u82 Z1338 82),(R Z5970 u77 77),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u48 Z2039 48),Z7048,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),(R (R Z7577 u21 21) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z507,Z5060,Z507,Z507⟩,⟨Z1499,Z6438,Z1499,Z1499⟩,⟨Z2203,Z7155,Z2203,Z2203⟩,⟨Z3191,(R (R Z7668 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z671,Z5256,Z671,Z671⟩,⟨(R u96 Z1655 96),Z6757,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,Z7271,Z2333,Z2333⟩,⟨Z3434,Z7815,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z737,Z5305,Z737,Z737⟩,⟨(R Z1763 u114 114),(R Z6784 u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2375 112),(R Z7305 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1181 119),Z5727,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1956,(R Z6933 u77 77),Z1956,Z1956⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z379,Z4779,Z379,Z379⟩,⟨Z1389,(R (R Z6121 u21 21) u85 85),Z1389,Z1389⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7080 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z7611,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z541,Z5116,Z541,Z541⟩,⟨(R u96 Z1548 96),Z6506,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2235,(R Z7194 u77 77),Z2235,Z2235⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7696,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5543,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,(R (R Z6822 u21 21) u85 85),Z1822,Z1822⟩,⟨(R u48 Z2410 48),(R (R Z7335 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z281,Z3832,Z281,Z281⟩,⟨(R u96 Z1238 96),Z5750,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1978,(R (R Z6977 u21 21) u85 85),Z1978,Z1978⟩,⟨Z2780,(R Z7451 u77 77),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z452 65),Z4915,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z6205,Z1410,Z1410⟩,⟨Z2145,(R (R (R Z7112 u21 21) u85 85) u116 116),Z2145,Z2145⟩,⟨Z3078,(R (R Z7635 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z569,Z5158,Z569,Z569⟩,⟨(R u96 Z1601 96),Z6646,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),(R (R Z7227 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3353,Z7739,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z158,Z158⟩,⟨Z941,Z5625,Z941,Z941⟩,⟨(R Z1869 u116 116),Z6862,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2466 48),(R Z7356 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z302,Z3874,Z302,Z302⟩,⟨(R Z1301 u81 81),Z5835,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u119 Z2017 119),(R Z7025 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2866,(R Z7481 u77 77),Z2866,Z2866⟩⟩,⟨⟨Z491,Z5007,Z491,Z491⟩,⟨(R u96 Z1450 96),(R Z6306 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2177,Z7135,Z2177,Z2177⟩,⟨(R u127 Z3145 127),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z626,Z5225,Z626,Z626⟩,⟨(R u32 Z1639 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2306,Z7246,Z2306,Z2306⟩,⟨Z3415,(R Z7786 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z186,Z3677,Z186,Z186⟩,⟨(R u82 Z1027 82),Z5658,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1922,Z6896,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7386 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z341,Z4540,Z341,Z341⟩,⟨(R u82 Z1347 82),Z6002,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2048 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7586,Z2958,Z2958⟩⟩,⟨⟨Z511,Z5065,Z511,Z511⟩,⟨(R Z1515 u77 77),(R (R Z6450 u21 21) u85 85),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2210,(R Z7162 u116 116),Z2210,Z2210⟩,⟨Z3202,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z679,Z5262,Z679,Z679⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6762,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2343 u77 77),(R Z7281 u116 116),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3441,Z7830,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z746,Z5369,Z746,Z746⟩,⟨(R u51 Z1775 51),(R Z6788 u77 77),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2385 112),Z7322,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z250,Z3758,Z250,Z250⟩,⟨(R Z1195 u85 85),Z5732,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1960,(R Z6944 u77 77),Z1960,Z1960⟩,⟨Z2749,(R (R (R Z7431 u21 21) u77 77) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z386,Z4834,Z386,Z386⟩,⟨Z1397,Z6134,Z1397,Z1397⟩,⟨Z2122,Z7097,Z2122,Z2122⟩,⟨Z3009,Z7616,Z3009,Z3009⟩⟩,⟨⟨Z548,Z5131,Z548,Z548⟩,⟨(R u96 Z1558 96),Z6557,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2240,(R Z7201 u77 77),Z2240,Z2240⟩,⟨Z3323,Z7707,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5596,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,(R (R Z6827 u21 21) u85 85),Z1834,Z1834⟩,⟨(R u112 Z2431 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5793,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,Z6982,Z1992,Z1992⟩,⟨(R Z2785 u114 114),(R (R Z7455 u77 77) u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z471,Z4926,Z471,Z471⟩,⟨(R u32 Z1419 32),Z6221,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2158,(R (R Z7117 u21 21) u85 85),Z2158,Z2158⟩,⟨(R Z3101 u128 128),(R (R Z7640 u21 21) u85 85),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z593,Z5170,Z593,Z593⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6686,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2275 112),(R (R Z7231 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3375,Z7747,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z164,Z3644,Z164,Z164⟩,⟨(R (R Z984 u81 81) u115 115),Z5630,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6872 u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z7361,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨(R Z1306 u81 81),Z5850,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2021,Z7037,Z2021,Z2021⟩,⟨(R u113 Z2921 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z5034,Z497,Z497⟩,⟨(R u96 Z1457 96),(R (R Z6326 u77 77) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2182,(R Z7139 u116 116),Z2182,Z2182⟩,⟨Z3163,(R (R Z7659 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z633,Z5239,Z633,Z633⟩,⟨(R u96 Z1644 96),Z6740,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2312,Z7255,Z2312,Z2312⟩,⟨Z3422,Z7800,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3688,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1119 u21 21),Z5684,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1931,Z6904,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7412 u77 77),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z348 u67 67),Z4745,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u82 Z1353 82),Z6031,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u112 Z2064 112),Z7060,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7594,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z520,Z5069,Z520,Z520⟩,⟨Z1519,(R (R Z6458 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2217,Z7175,Z2217,Z2217⟩,⟨(R Z3207 u128 128),(R (R Z7679 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z714,Z5266,Z714,Z714⟩,⟨Z1725,Z6768,Z1725,Z1725⟩,⟨(R Z2347 u77 77),Z7286,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3447,(R Z7842 u116 116),Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31723 ok31723)
