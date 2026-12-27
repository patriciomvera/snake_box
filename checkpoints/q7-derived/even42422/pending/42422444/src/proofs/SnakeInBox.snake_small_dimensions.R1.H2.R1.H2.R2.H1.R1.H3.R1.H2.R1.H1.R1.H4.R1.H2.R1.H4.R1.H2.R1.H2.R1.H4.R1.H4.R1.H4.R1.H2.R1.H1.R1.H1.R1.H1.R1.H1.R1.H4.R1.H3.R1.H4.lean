import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s27676 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 6862900447727854010392) (lf 1106053) (lf 1106053)) (node (lf 98967590576260) (lf 7822320302841473335342) (lf 98967590576260) (lf 98967590576260)) (node (lf 120410416455883) (lf 17248632950) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 90167872618516) (lf 2007157) (lf 2007157))) (node (node (lf 95118293082253) (lf 9297870667660967264284) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9298239990318203011150) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 909811796251197448) (lf 120410953392339) (lf 120410953392339)) (node (lf 1056889) (lf 882787997316579350) (lf 1056889) (lf 1056889))) (node (node (lf 46732801187861) (lf 8855364982673246896156) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 88520215658510) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 76973732954124) (lf 16711885015) (lf 16711885015)) (node (lf 3359067) (lf 801730901544681508) (lf 3359067) (lf 3359067))) (node (node (lf 8043618172539944263826) (lf 9298140884738121613342) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 801725404724740122) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 7231817309306648477710) (lf 14967070927) (lf 14967070927)) (node (lf 9371657637358869921808) (lf 97864454570034) (lf 9371657637358869921808) (lf 9371657637358869921808)))) (node (node (node (lf 10134610055) (lf 7527046284777389129752) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826477860678565896) (lf 7822320306140008218676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793849541) (lf 17249026152) (lf 121509793849541) (lf 121509793849541)) (node (lf 138554908508340) (lf 137450899259412) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 25290780835855) (lf 7600833263271384809500) (lf 25290780835855) (lf 25290780835855)) (node (lf 100617462112403) (lf 9372063014101892137072) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 137448080588808) (lf 64327672045589) (lf 64327672045589)) (node (lf 3522833) (lf 738675003834531866) (lf 3522833) (lf 3522833))) (node (node (lf 100615985504407) (lf 9298275991627431346204) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455804051482) (lf 1157540562485264398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510733439131) (lf 738667311682322444) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408249) (lf 1126015366570065956) (lf 3408249) (lf 3408249))) (node (node (lf 103914386186381) (lf 7822239234749645635624) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 882795697723179044) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 7231925395697705566222) (lf 1827037) (lf 1827037)) (node (lf 7527055287578597376016) (lf 1098986069137719364) (lf 7527055287578597376016) (lf 7527055287578597376016)))) (node (node (node (lf 110512261111941) (lf 7822320290746845429784) (lf 110512261111941) (lf 110512261111941)) (node (lf 3020201997) (lf 8855401025763917086774) (lf 3020201997) (lf 3020201997)) (node (lf 1504253957957607438) (lf 1125976881783472136) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1153058410180837560) (lf 16778067988) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7600842271574581174410) (lf 9297969746852769595420) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702859460787) (lf 1157522969896304648) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269854716100) (lf 1098989368880562184) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3424553) (lf 909824991598886938) (lf 3424553) (lf 3424553))) (node (node (lf 13745439023113) (lf 7822230222052832739358) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 107762944606228) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 801717707405148172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3539327) (lf 107760058925094) (lf 3539327) (lf 3539327))) (node (node (lf 86441664369572614550765582) (lf 9371846801737359360040) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5100863557) (lf 115459526115366) (lf 5100863557) (lf 5100863557)) (node (lf 66528037642281) (lf 945833994053369870) (lf 66528037642281) (lf 66528037642281)) (node (lf 7896107262643771342864) (lf 1126034061355024466) (lf 7896107262643771342864) (lf 7896107262643771342864)))) (node (node (node (lf 13624369291) (lf 9371909843336049639448) (lf 13624369291) (lf 13624369291)) (node (lf 4228243471) (lf 9372026955618059157562) (lf 4228243471) (lf 4228243471)) (node (lf 7583965201) (lf 74773770174472) (lf 7583965201) (lf 7583965201)) (node (lf 1711438235534327868) (lf 1125990076862726166) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 114908697059469) (lf 9297996768450533867548) (lf 114908697059469) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 1157515273583230988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917878962176150) (lf 7231763265011608305676) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3375433) (lf 1098962979259219994) (lf 3375433) (lf 3375433))) (node (node (lf 50031738740763) (lf 7822320294045380313118) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 882794047717539862) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 76973733642252) (lf 16980353237) (lf 16980353237)) (node (lf 6862891436130552741904) (lf 16778182694) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 1319071) (lf 9372080988917983051816) (lf 1319071) (lf 1319071)) (node (lf 5973286981) (lf 111063828299809) (lf 5973286981) (lf 5973286981)) (node (lf 1974479) (lf 1098960780235292692) (lf 1974479) (lf 1974479)) (lf 9372080975723843518480)))) (node (node (node (node (lf 1204359) (lf 7895918115857467949080) (lf 1204359) (lf 1204359)) (node (lf 3624206375) (lf 7896161322331974303790) (lf 3624206375) (lf 3624206375)) (node (lf 119860593524939) (lf 115459526295634) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727329169461) (lf 13556301844) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112711552966797) (lf 6715371533333206204444) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 9298122900026426048596) (lf 11879686289) (lf 11879686289)) (node (lf 117661972979858) (lf 7231862342004387381256) (lf 117661972979858) (lf 117661972979858)) (node (lf 2105593) (lf 945866982489210902) (lf 2105593) (lf 2105593))) (node (node (lf 46182978256917) (lf 9150539909450900865052) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416639129) (lf 1157509776159227918) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 7231799293808627335180) (lf 14564368537) (lf 14564368537)) (node (lf 3440993) (lf 882795693897973796) (lf 3440993) (lf 3440993))) (node (node (lf 1286173) (lf 9372080983420424912926) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 141300801421338) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 1125984578767634446) (lf 17114587351) (lf 17114587351)) (node (lf 7600815242275805528080) (lf 945866985576218692) (lf 7600815242275805528080) (lf 7600815242275805528080)))) (node (node (node (lf 40133852274697) (lf 7379508360984463310872) (lf 40133852274697) (lf 40133852274697)) (node (lf 101166882300068) (lf 9372026952319524274228) (lf 101166882300068) (lf 101166882300068)) (node (lf 13758980237) (lf 17249026166) (lf 13758980237) (lf 13758980237)) (node (lf 69826975031351) (lf 107760058925076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96216999387275) (lf 9297933718055750565916) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266662445202) (lf 13557309569) (lf 102266662445202) (lf 102266662445202)) (node (lf 119311307530437) (lf 801715507442368520) (lf 119311307530437) (lf 119311307530437)) (node (lf 3473689) (lf 738675008263716890) (lf 3473689) (lf 3473689))) (node (node (lf 118208171532435) (lf 9297915704756752678942) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 88520216461326) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 801717702841647116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3539321) (lf 137449960292388) (lf 3539321) (lf 3539321))) (node (node (lf 990895282853224602) (lf 9371765736944066543656) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548473) (lf 90168611373092) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 801718806916775950) (lf 1826977) (lf 1826977)) (node (lf 7379508356586416799760) (lf 1098993771356258386) (lf 7379508356586416799760) (lf 7379508356586416799760)))) (node (node (node (lf 110512261243017) (lf 9298059816646293913624) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 9372026953419035902006) (lf 11879686309) (lf 11879686309)) (node (lf 14966972619) (lf 7748272096877392019464) (lf 14966972619) (lf 14966972619)) (node (lf 139105067032763) (lf 6051225692985136201750) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 9346855575561) (lf 7822239228152575868956) (lf 9346855575561) (lf 9346855575561)) (node (lf 846777897163571364) (lf 88519813693448) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7986683991) (lf 945830696458010632) (lf 7986683991) (lf 7986683991)) (node (lf 3506477) (lf 882790196339834906) (lf 3506477) (lf 3506477))) (node (node (lf 84628054252200188107194376) (lf 7896026205547059920926) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 10805379092) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 9002893890470824935436) (lf 6241869853) (lf 6241869853)) (node (lf 6346364587667236257808) (lf 134153975529510) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 105014031999119) (lf 9298086847040151207976) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747289221) (lf 134151224066086) (lf 117111747289221) (lf 117111747289221)) (node (lf 61579698176040) (lf 78073245270030) (lf 61579698176040) (lf 61579698176040)) (node (lf 7822338300747308433424) (lf 16778182760) (lf 7822338300747308433424) (lf 7822338300747308433424)))) (node (node (node (lf 42333143965709) (lf 6346391615862070296604) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 7896161336625625464904) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 5682272789415183171592) (lf 14027448465) (lf 14027448465)) (node (lf 16980598973) (lf 82470351716374) (lf 16980598973) (lf 16980598973))) (node (node (lf 7674638256168252850312) (lf 7822320292945868685340) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 855785096552530070) (lf 111061480079372) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1777753) (lf 639588120819515404) (lf 1777753) (lf 1777753)) (node (lf 3391821) (lf 801730896981180452) (lf 3391821) (lf 3391821))) (node (node (lf 49481915809819) (lf 7600977379558972555294) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341807) (lf 88520753217558) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 738668406630416398) (lf 16980353181) (lf 16980353181)) (node (lf 7895909104260166680592) (lf 9002893911361545863218) (lf 7895909104260166680592) (lf 7895909104260166680592))) (node (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 107762944901188) (lf 7047159881) (lf 7047159881)) (node (lf 16174932143) (lf 882790193923571732) (lf 16174932143) (lf 16174932143)) (lf 6420169582758764707864)))) (node (node (node (node (lf 11074084997) (lf 6420223625954293252120) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 9150666020136072118318) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 115459526410322) (lf 1679437) (lf 1679437)) (node (lf 68177573347380) (lf 7919157268) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 7527046286980976582794) (lf 7822176177757792567324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686353) (lf 9372026969911710318676) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610195) (lf 9002749773083725561864) (lf 64327403610195) (lf 64327403610195)) (node (lf 3482023) (lf 137452510691350) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 9298122869240100470812) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 88520215805966) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 675616917838544908) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3539297) (lf 945866983428735012) (lf 3539297) (lf 3539297))) (node (node (lf 33537051025421) (lf 8855220874082240544808) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 141297579786266) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 7748371179367729233934) (lf 17114587295) (lf 17114587295)) (node (lf 9371702673355143708688) (lf 137452511068228) (lf 9371702673355143708688) (lf 9371702673355143708688)))) (node (node (node (lf 39584029343753) (lf 7379517368183718068248) (lf 39584029343753) (lf 39584029343753)) (node (lf 828759099802157192) (lf 8855274924974350483510) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738501) (lf 6051162634893771505672) (lf 14832738501) (lf 14832738501)) (node (lf 2039929) (lf 134153975529492) (lf 2039929) (lf 2039929))) (node (node (lf 113810124972175) (lf 7822203199355556839452) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661834773) (lf 88519813005320) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319301) (lf 909834885995724808) (lf 134704470319301) (lf 134704470319301)) (node (lf 3440925) (lf 882790193923670042) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145159) (lf 8043555122140730982430) (lf 118209782145159) (lf 118209782145159)) (node (lf 855787295844221082) (lf 88520752545812) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120410684874907) (lf 76972793577484) (lf 120410684874907) (lf 120410684874907)) (node (lf 3441021) (lf 97863514603558) (lf 3441021) (lf 3441021))) (node (node (lf 17044242358287) (lf 9371783751342576058408) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 141298250989604) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 882783599270068238) (lf 1810593) (lf 1810593)) (node (lf 7822239221555506102288) (lf 13556957288) (lf 7822239221555506102288) (lf 7822239221555506102288)))) (node (node (node (lf 7379454317793297612932) (lf 8855364980474223640600) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611185293) (lf 8855337977568157040698) (lf 11611185293) (lf 11611185293)) (node (lf 999913480378728590) (lf 675614712372822024) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144052860663316666) (lf 693636812966674454) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 44531361882121) (lf 7379535384781250838556) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 137449759113224) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 137448081129480) (lf 65426781003799) (lf 65426781003799)) (node (lf 3391803) (lf 945866982757646362) (lf 3391803) (lf 3391803))) (node (node (lf 972865490711134344) (lf 7600896314765679738910) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 17247944724) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1098989369148997644) (lf 8389369933) (lf 8389369933)) (node (lf 7600743184681767469072) (lf 1098993765584617510) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 8191210140627843104918) (lf 9371900844932887904296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 116561924366468) (lf 16778534950) (lf 116561924366468) (lf 116561924366468)) (node (lf 16174915757) (lf 137448483897358) (lf 16174915757) (lf 16174915757)) (lf 7896161305839299887120))) (node (node (node (lf 41783321034765) (lf 7379409283991684235292) (lf 41783321034765) (lf 41783321034765)) (node (lf 7583703087) (lf 9150548940839411433544) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 7231799291609604079624) (lf 16174948553) (lf 16174948553)) (node (lf 1720445434923302974) (lf 7231925400095752077334) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 14161207443) (lf 9298059818845317169180) (lf 14161207443) (lf 14161207443)) (node (lf 104465954168982) (lf 76972793536524) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973385289) (lf 738667307118788620) (lf 5973385289) (lf 5973385289)) (node (lf 3359055) (lf 90166933110820) (lf 3359055) (lf 3359055))) (node (node (lf 120407194820755) (lf 7896161313535881281566) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 88520753332246) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 78072305057806) (lf 6376087583) (lf 6376087583)) (node (lf 6198817656675055681552) (lf 111062620635186) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 3489988645) (lf 7896161321232462676012) (lf 3489988645) (lf 3489988645)) (node (lf 114912455598217) (lf 115462278226002) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114456239) (lf 84670314397716) (lf 17114456239) (lf 17114456239)) (lf 7526974227183351070744)))) (node (node (node (node (lf 13221798021) (lf 7379454317788934766616) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 9372080992216517935150) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191222284) (lf 134151224066152) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104664330421) (lf 945853783786012692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 25840603766799) (lf 9371702679952213475356) (lf 25840603766799) (lf 25840603766799)) (node (lf 3624304691) (lf 9372026971011221946454) (lf 3624304691) (lf 3624304691)) (node (lf 64327135158341) (lf 882780298319020040) (lf 64327135158341) (lf 64327135158341)) (node (lf 3408145) (lf 1126015365630541846) (lf 3408145) (lf 3408145))) (node (node (lf 47282624118807) (lf 9298140883638609985564) (lf 47282624118807) (lf 47282624118807)) (node (lf 1531963) (lf 1157532865903755278) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625000986) (lf 693631315408535564) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3457393) (lf 137452510806052) (lf 3457393) (lf 3457393))) (node (node (lf 85837127537679366701088780) (lf 7379508369780556333096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1056825) (lf 141297579900954) (lf 1056825) (lf 1056825)) (node (lf 778321) (lf 111060204175374) (lf 778321) (lf 778321)) (node (lf 7822194185559232315408) (lf 1126015368717549636) (lf 7822194185559232315408) (lf 7822194185559232315408)))) (node (node (node (lf 110510650499207) (lf 9371765728147973521432) (lf 110510650499207) (lf 110510650499207)) (node (lf 483375) (lf 9150485880549023481910) (lf 483375) (lf 483375)) (node (lf 8117504253868195217548) (lf 909804099669688328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 113643749955257345633878072) (lf 115456640434196) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113811198828687) (lf 6862999529118679597084) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987297813) (lf 725164211529007112) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573217476) (lf 882780301674709000) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3408159) (lf 1098962979258679322) (lf 3408159) (lf 3408159))) (node (node (lf 7896026202252887867526) (lf 7822203200455068467230) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126003273486450842) (lf 141298250317844) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8191345281055680184474) (lf 909824990659362828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3359103) (lf 111063828299814) (lf 3359103) (lf 3359103))) (node (node (lf 52228882915343) (lf 8043681228427855724584) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 13556301857) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 111060204716046) (lf 2105553) (lf 2105553)) (node (lf 8043618164838932889616) (lf 16778870902) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 10403029131) (lf 9298113859841822457880) (lf 10403029131) (lf 10403029131)) (node (lf 3288719399) (lf 8855419042361449857082) (lf 3288719399) (lf 3288719399)) (node (lf 5436465169) (lf 801715503818244104) (lf 5436465169) (lf 5436465169)) (node (lf 68727329235005) (lf 7231862349700968775702) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 82209907429036952849072136) (lf 7896044218846057807900) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 725162012774154252) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 5534662810227242549260) (lf 119311441748119) (lf 119311441748119)) (node (lf 3473729) (lf 137452510724122) (lf 3473729) (lf 3473729))) (node (node (lf 1269787) (lf 9150422816960100646942) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 88520752676886) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 9002956940865608237068) (lf 14832853197) (lf 14832853197)) (node (lf 5829873768000938803216) (lf 7919697958) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 270367) (lf 9371909852132142661672) (lf 270367) (lf 270367)) (node (lf 704584) (lf 1157559256599134258) (lf 704584) (lf 704584)) (node (lf 16107798700) (lf 882787994900283412) (lf 16107798700) (lf 16107798700)) (lf 9298122862643030704144))) (node (node (node (lf 112709673787531) (lf 7895918118056491204636) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 9372062992111659581512) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 675614718815289352) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153061709118423230) (lf 9002812831175090257942) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 945853788618670227) (lf 8043699236229295472668) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825655833) (lf 1098966829160628236) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 111060069810188) (lf 5973286937) (lf 5973286937)) (node (lf 3424597) (lf 7231925407792333471780) (lf 3424597) (lf 3424597))) (node (node (lf 120409073868947) (lf 9298122870339612098590) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 738678859909857306) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 6567716508253387145230) (lf 8523604047) (lf 8523604047)) (node (lf 7526983229984559317008) (lf 945853785262669874) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 99517413499013) (lf 7896026214343152943150) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699776136) (lf 17248632936) (lf 114362699776136) (lf 114362699776136)) (node (lf 13577380161131920359472) (lf 111061680554004) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 1138821) (lf 7379409281792660979736) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 8855337970971087274030) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 16778870945) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867093) (lf 137449959620628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552868493) (lf 9371657643955939688476) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 9372026966613175435342) (lf 11879702673) (lf 11879702673)) (node (lf 118211795902611) (lf 693629116385280008) (lf 118211795902611) (lf 118211795902611)) (node (lf 1056881) (lf 9002893895968383074326) (lf 1056881) (lf 1056881))) (node (node (lf 28589181566997) (lf 7896161312436369653788) (lf 28589181566997) (lf 28589181566997)) (node (lf 8120639513) (lf 725162012908371982) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 137448348876812) (lf 14564384921) (lf 14564384921)) (node (lf 3391835) (lf 1125997774383759396) (lf 3391835) (lf 3391835))) (node (node (lf 8043618172539944263818) (lf 9371927861033094037534) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 882794047985975322) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 7748326143371455447054) (lf 17114587355) (lf 17114587355)) (node (lf 6420223621556246741008) (lf 137450899701810) (lf 6420223621556246741008) (lf 6420223621556246741008)))) (node (node (node (lf 82472902656135) (lf 7895981166252251250712) (lf 82472902656135) (lf 82472902656135)) (node (lf 97318121808009) (lf 9150539922645040398388) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 134151224082548) (lf 13758980293) (lf 13758980293)) (node (lf 69827109511255) (lf 111063828299796) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 42882966880271) (lf 7822194192156302082076) (lf 42882966880271) (lf 42882966880271)) (node (lf 102816485367955) (lf 9372081028500401651824) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 7231925392399170682888) (lf 64327135043605) (lf 64327135043605)) (node (lf 3375385) (lf 7231862351899992031258) (lf 3375385) (lf 3375385))) (node (node (lf 118208171548823) (lf 6715371534432717832222) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399648923) (lf 88520216346638) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 9002749775282748817420) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424633) (lf 90167873175588) (lf 3424633) (lf 3424633))) (node (node (lf 121506572230797) (lf 7896026211044618059816) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 111061681578020) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 909824990793580558) (lf 1827033) (lf 1827033)) (node (lf 7600842263873569800208) (lf 1126034060415500356) (lf 7600842263873569800208) (lf 7600842263873569800208)))) (node (node (node (lf 92919001391241) (lf 7896107267041817853976) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094009357) (lf 9150548930943806783542) (lf 4094009357) (lf 4094009357)) (node (lf 14027448523) (lf 6051171642093026263048) (lf 14027448523) (lf 14027448523)) (node (lf 140754200232120) (lf 134148338384916) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 7600842271574581174406) (lf 9371756723147742019612) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702322573477) (lf 882794046778015752) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 111059802177544) (lf 1761367) (lf 1761367)) (node (lf 3457321) (lf 7748434236359582302234) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346069) (lf 6863008537417445982238) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107771) (lf 13557309460) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 909834886264160268) (lf 6241869909) (lf 6241869909)) (node (lf 5756068777307456864272) (lf 137452107366438) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 87421577519247) (lf 7822347321140702724136) (lf 87421577519247) (lf 87421577519247)) (node (lf 5637734469) (lf 141301337702438) (lf 5637734469) (lf 5637734469)) (node (lf 62129453998121) (lf 945833994992893966) (lf 62129453998121) (lf 62129453998121)) (node (lf 8043681215233716191248) (lf 137453047300178) (lf 8043681215233716191248) (lf 8043681215233716191248)))) (node (node (node (lf 909811796654784651) (lf 9298239960631389061144) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879702671) (lf 9372062984415078187066) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 1098953083653881864) (lf 14027448525) (lf 14027448525)) (node (lf 14020102025498824769596) (lf 882787994900414486) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 114908697043081) (lf 9371783744745506291740) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 88520081588236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118761685926038) (lf 7748272099076415275020) (lf 118761685926038) (lf 118761685926038)) (node (lf 3424585) (lf 84670315036698) (lf 3424585) (lf 3424585))) (node (node (lf 31887850700827) (lf 7896107270340352737310) (lf 31887850700827) (lf 31887850700827)) (node (lf 9298010295745849426076) (lf 111061480161302) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832803997) (lf 137448349564940) (lf 14832803997) (lf 14832803997)) (node (lf 7379400270195359711248) (lf 909834888814297138) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 1319069) (lf 7527055302971760164908) (lf 1319069) (lf 1319069)) (node (lf 7047028805) (lf 111063829061700) (lf 7047028805) (lf 7047028805)) (node (lf 1974447) (lf 82471291109396) (lf 1974447) (lf 1974447)) (lf 5829873772398985314328)))) (node (node (node (node (lf 1204363) (lf 8043492068447412797464) (lf 1204363) (lf 1204363)) (node (lf 3624255527) (lf 9150548926545760272430) (lf 3624255527) (lf 3624255527)) (node (lf 113263389532298) (lf 115457378811986) (lf 113263389532298) (lf 113263389532298)) (node (lf 68177774944340) (lf 115454224154644) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 6346382602072256233604) (lf 6862945485923151052828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 9371909876321398472788) (lf 16174686381) (lf 16174686381)) (node (lf 119860996235410) (lf 909817293809418248) (lf 119860996235410) (lf 119860996235410)) (node (lf 2105585) (lf 111060741586966) (lf 2105585) (lf 2105585))) (node (node (lf 1237015) (lf 9298113862040845713436) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 738668406630522894) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 909809597496344588) (lf 16711885001) (lf 16711885001)) (node (lf 3473761) (lf 9002893903664964468772) (lf 3473761) (lf 3473761))) (node (node (lf 15944730714125) (lf 6715398561528040243240) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 945844442769276954) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 738668406764765198) (lf 14967038111) (lf 14967038111)) (node (lf 7822176171160722800656) (lf 111063828594756) (lf 7822176171160722800656) (lf 7822176171160722800656)))) (node (node (node (lf 40134926016521) (lf 7822230218754297856024) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768365985928) (lf 9372062981116543303732) (lf 96768365985928) (lf 96768365985928)) (node (lf 14027432133) (lf 5239505895649074839560) (lf 14027432133) (lf 14027432133)) (node (lf 69277286588502) (lf 137452107366420) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 96216999387271) (lf 7379481341585722294300) (lf 96216999387271) (lf 96216999387271)) (node (lf 102266796662930) (lf 725156514947497992) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704738771155) (lf 9002812823478508863496) (lf 134704738771155) (lf 134704738771155)) (node (lf 3490073) (lf 9002749782979330211866) (lf 3490073) (lf 3490073))) (node (node (lf 100615985488007) (lf 9371702681051725103134) (lf 100615985488007) (lf 100615985488007)) (node (lf 138001528610995) (lf 141296774594574) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003676356811) (lf 882782497342275596) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375485) (lf 882803388063301670) (lf 3375485) (lf 3375485))) (node (node (lf 8117414157133615939724) (lf 7379535391378320605224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 141298250874916) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 1125997772907364366) (lf 1810649) (lf 1810649)) (node (lf 7822230214356251344912) (lf 115462277873746) (lf 7822230214356251344912) (lf 7822230214356251344912)))) (node (node (node (lf 6198790635083801870468) (lf 7896125281440327368728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686285) (lf 9372062982216054931510) (lf 11879686285) (lf 11879686285)) (node (lf 122609439694991) (lf 639585920856735752) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204578660539) (lf 6567734527049943171094) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 26939175854093) (lf 7896026204447548293148) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 141296371826696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054867) (lf 1126015364691017736) (lf 6376054867) (lf 6376054867)) (node (lf 3359031) (lf 9002893898167406329882) (lf 3359031) (lf 3359031))) (node (node (lf 101715094462601) (lf 9297978755151535980574) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 17247830036) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 882782500697964556) (lf 6241820749) (lf 6241820749)) (node (lf 6420151563962208682000) (lf 13556957222) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 122606218043535) (lf 9371873823335123632168) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561924391109) (lf 141303619682342) (lf 116561924391109) (lf 116561924391109)) (node (lf 65977744687144) (lf 137448483782670) (lf 65977744687144) (lf 65977744687144)) (node (lf 7896125277042280857616) (lf 137455329001588) (lf 7896125277042280857616) (lf 7896125277042280857616)))) (node (node (node (lf 42334217707533) (lf 6641539521041959993372) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 8855392028460266979400) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 6051207670890045292552) (lf 14027432137) (lf 14027432137)) (node (lf 16980549821) (lf 1098960780235423766) (lf 16980549821) (lf 16980549821))) (node (node (lf 7674638256168252833928) (lf 7896107269240841109532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465954169010) (lf 141300801306636) (lf 104465954169010) (lf 104465954169010)) (node (lf 5973401685) (lf 1125977981563551756) (lf 5973401685) (lf 5973401685)) (node (lf 3457357) (lf 882795691481808932) (lf 3457357) (lf 3457357))) (node (node (lf 87421711769747) (lf 7896125284738862252062) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 141297311350806) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 882783596853755918) (lf 6376087639) (lf 6376087639)) (node (lf 8043483056850111528976) (lf 882803391418892338) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 29140078370853) (lf 8043618180232095678508) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028745) (lf 1157559257807093828) (lf 7047028745) (lf 7047028745)) (node (lf 2089167) (lf 111061009383444) (lf 2089167) (lf 2089167)) (lf 6715317487938654404632)))) (node (node (node (node (lf 13221568645) (lf 6641584554839210524696) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9298239972726016966702) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 141301337997394) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028053) (lf 16777527316) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7527046286980775231620) (lf 7895963154052764991516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8855234388183685070992) (lf 9372062998708729348180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972369429) (lf 738665113598590984) (lf 48933972369429) (lf 48933972369429)) (node (lf 3514795) (lf 945838392099880982) (lf 3514795) (lf 3514795))) (node (node (lf 47832447049751) (lf 9371909845535072895004) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 141296773939214) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 6567734521552385032204) (lf 1794139) (lf 1794139)) (node (lf 3375473) (lf 111061681111076) (lf 3375473) (lf 3375473))) (node (node (lf 51129237069837) (lf 9150368779262130241576) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 1098966830100152346) (lf 499769) (lf 499769)) (node (lf 9371950412022486253726) (lf 738668411193950222) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 6420241635954756255760) (lf 945863680867319876) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 39585103085577) (lf 7600878297068635340824) (lf 39585103085577) (lf 39585103085577)) (node (lf 3959808045) (lf 9150422830154240180278) (lf 3959808045) (lf 3959808045)) (node (lf 121509793800333) (lf 630578717172793352) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528440393833) (lf 13556957204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96217938911371) (lf 7895990175650529263644) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 141296371138568) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771141) (lf 7748515291257270468616) (lf 134704738771141) (lf 134704738771141)) (node (lf 3473693) (lf 111061009481754) (lf 3473693) (lf 3473693))) (node (node (lf 6715326495144419672198) (lf 9371720695450234617886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004373065261234) (lf 88521021014036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003407855771) (lf 76973733101580) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473789) (lf 1098976173398310950) (lf 3473789) (lf 3473789))) (node (node (lf 34636696870935) (lf 7600959370658021179432) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 97867339808806) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 882783600209592334) (lf 1777873) (lf 1777873)) (node (lf 7896026197850478526480) (lf 16778870888) (lf 7896026197850478526480) (lf 7896026197850478526480)))) (node (node (node (lf 7379454317793767399558) (lf 7896161310237346398232) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12684992653) (lf 8043699252721969889338) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 693629111150739464) (lf 5436465229) (lf 5436465229)) (node (lf 138555311210682) (lf 693636813906198550) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 82208726765350394861289480) (lf 7527109337371195686940) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424767508519) (lf 725157614727577612) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907479) (lf 1126034056388968456) (lf 65427317907479) (lf 65427317907479)) (node (lf 3375425) (lf 111061010022426) (lf 3375425) (lf 3375425))) (node (node (lf 972878685320454294) (lf 7822257243650597011486) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 16778534932) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 111060070613004) (lf 6241755165) (lf 6241755165)) (node (lf 7822104113566684741648) (lf 115456640434214) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 8191210140627843104910) (lf 8855401018067335692328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5839118409) (lf 17249026086) (lf 5839118409) (lf 5839118409)) (node (lf 16980222125) (lf 693636807732150292) (lf 16980222125) (lf 16980222125)) (lf 8855391997673941401616))) (node (node (node (lf 41784394776589) (lf 7526983236581629083676) (lf 41784394776589) (lf 41784394776589)) (node (lf 3288703017) (lf 9298122893429356281928) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 909809597227909128) (lf 14027399313) (lf 14027399313)) (node (lf 14093889002893308837950) (lf 909824991330451478) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 12013756563) (lf 9371846795140289593372) (lf 12013756563) (lf 12013756563)) (node (lf 104465887019158) (lf 88520082128908) (lf 104465887019158) (lf 104465887019158)) (node (lf 8120901717) (lf 76968364245004) (lf 8120901717) (lf 8120901717)) (node (lf 3457359) (lf 1098968476816818212) (lf 3457359) (lf 3457359))) (node (node (lf 102815008776331) (lf 8043735266125826129950) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 141297311465494) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 78073244581902) (lf 6376054863) (lf 6376054863)) (node (lf 6346391609265000529936) (lf 1098989371699134514) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 3490021413) (lf 9298122878036193493036) (lf 3490021413) (lf 3490021413)) (node (lf 119310502109321) (lf 13556842529) (lf 119310502109321) (lf 119310502109321)) (node (lf 139654084542638) (lf 137449288450068) (lf 139654084542638) (lf 139654084542638)) (lf 7822122132363240767512)))) (node (node (node (node (lf 882795696314450053) (lf 7600815246673852039192) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727112224777) (lf 9371765743541136310324) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493409292) (lf 141303619682408) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138555110105300) (lf 97863514603540) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 43432789811215) (lf 6420241642551826022428) (lf 43432789811215) (lf 43432789811215)) (node (lf 3892740147) (lf 9372062999808240975958) (lf 3892740147) (lf 3892740147)) (node (lf 46734814781461) (lf 111059801522184) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440913) (lf 82471291781142) (lf 3440913) (lf 3440913))) (node (node (lf 87421443301523) (lf 9371927859933582409756) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638576115739) (lf 111061480095758) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154291458074) (lf 693631316348059660) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3482023) (lf 945846088681275428) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 7822230227550390878248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1056817) (lf 137449759260698) (lf 1056817) (lf 1056817)) (node (lf 761937) (lf 945833992576614414) (lf 761937) (lf 761937)) (node (lf 7895981161854204739600) (lf 1098986069003403332) (lf 7895981161854204739600) (lf 7895981161854204739600)))) (node (node (node (lf 110512261111943) (lf 7379535382582227583000) (lf 110512261111943) (lf 110512261111943)) (node (lf 3892690988) (lf 9371846809433940754486) (lf 3892690988) (lf 3892690988)) (node (lf 1695823) (lf 7748263089678137262088) (lf 1695823) (lf 1695823)) (node (lf 136905641107641) (lf 137453047005204) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6420178585566483398790) (lf 7822230220953321111580) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 738678858701897736) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 1126007668109508616) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3440927) (lf 84670314496026) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551489900678) (lf 7895990176750040891422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1126004372998078618) (lf 10804838420) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956933029675162) (lf 7748434228663000907788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 945863679390810150) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 8855337967672552390696) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 13557309478) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 1098989369283215374) (lf 1712289) (lf 1712289)) (node (lf 7527172381168909221904) (lf 115456640614482) (lf 7527172381168909221904) (lf 7527172381168909221904)))) (node (node (node (lf 13624254603) (lf 9371900836136794882072) (lf 13624254603) (lf 13624254603)) (node (lf 3288719375) (lf 9150566947541339553850) (lf 3288719375) (lf 3288719375)) (node (lf 5436448785) (lf 882780298318872584) (lf 5436448785) (lf 5436448785)) (node (lf 1711438235534524508) (lf 909817294748942358) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 82209907429036952849055752) (lf 8043618171436002656284) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 1157507577001721868) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631447) (lf 5682236762817187397644) (lf 122609976631447) (lf 122609976631447)) (node (lf 3506497) (lf 945840591123136538) (lf 3506497) (lf 3506497))) (node (node (lf 32437673631771) (lf 9297996769550045495326) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 141297310810134) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 945832895481266188) (lf 16980353243) (lf 16980353243)) (node (lf 6198808649475800924176) (lf 16778068006) (lf 6198808649475800924176) (lf 6198808649475800924176))) (node (node (lf 270365) (lf 9298239969427482083368) (lf 270365) (lf 270365)) (node (lf 704590) (lf 141299190513714) (lf 704590) (lf 704590)) (node (lf 16913105068) (lf 111060740915220) (lf 16913105068) (lf 16913105068)) (lf 9298239956233342550032))) (node (node (node (lf 112711552835723) (lf 8043492070646436053020) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 9298113888429124780108) (lf 7583703081) (lf 7583703081)) (node (lf 5772050515) (lf 1125982379341692936) (lf 5772050515) (lf 5772050515)) (node (lf 2105473) (lf 801723204963287062) (lf 2105473) (lf 2105473))) (node (node (lf 29139004497941) (lf 9298077833243826683932) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 1157559254048997388) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 945832893064839180) (lf 8120901657) (lf 8120901657)) (node (lf 3490133) (lf 909824992269975588) (lf 3490133) (lf 3490133))) (node (node (lf 120409073868939) (lf 9371909846634584522782) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 88521021112346) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 7231799294908138962958) (lf 6375989279) (lf 6375989279)) (node (lf 7822131135164449013776) (lf 9002956961756329164850) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 98967590600869) (lf 9150404811357684154414) (lf 98967590600869) (lf 98967590600869)) (node (lf 118760746287240) (lf 134153975898228) (lf 118760746287240) (lf 118760746287240)) (node (lf 13577380161131920359472) (lf 945846087204503572) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9371648634557661675544))))) (node (node (node (node (node (lf 1204357) (lf 7600770210677578252312) (lf 1204357) (lf 1204357)) (node (lf 29689901285415) (lf 9150485876150976970798) (lf 29689901285415) (lf 29689901285415)) (node (lf 120410282221707) (lf 17249026250) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867061) (lf 97859890626580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112710479093893) (lf 6346436651858344083484) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686383) (lf 8855401042256591503444) (lf 16174686383) (lf 16174686383)) (node (lf 120410819158163) (lf 693629117324804104) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105599) (lf 882787998256103446) (lf 2105599) (lf 2105599))) (node (node (lf 46181367611413) (lf 8043735265026314502172) (lf 46181367611413) (lf 46181367611413)) (node (lf 12416639157) (lf 1157507577135939598) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 5682272791614206427148) (lf 14564368585) (lf 14564368585)) (node (lf 3375457) (lf 909834887874773028) (lf 3375457) (lf 3375457))) (node (node (lf 8043618171440365453450) (lf 9372026940224896368670) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 1157532866709061658) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 693632414920163342) (lf 14967070879) (lf 14967070879)) (node (lf 6862945479326081286160) (lf 1126034059207540786) (lf 6862945479326081286160) (lf 6862945479326081286160)))) (node (node (node (lf 1122313) (lf 7379481339386699038744) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 9298113875234985246772) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 141304023384180) (lf 112713566560397) (lf 112713566560397)) (node (lf 69827109511223) (lf 107759119400980) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 42884040622095) (lf 7895981168451274506268) (lf 42884040622095) (lf 42884040622095)) (node (lf 102266796671155) (lf 88520082333708) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762974726248130400632852) (lf 909824990390927368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3408153) (lf 909817295017377818) (lf 3408153) (lf 3408153))) (node (node (lf 118209782161559) (lf 7379454321087469649950) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001394393267) (lf 141296774479886) (lf 138001394393267) (lf 138001394393267)) (node (lf 122610245066955) (lf 738667312621846540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 137449960177700) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228684) (lf 8855256902879259574312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 141300801503268) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 7748434229762512535566) (lf 1827025) (lf 1827025)) (node (lf 7822203192758487072784) (lf 137452107776068) (lf 7822203192758487072784) (lf 7822203192758487072784)))) (node (node (node (lf 110511187435657) (lf 8043681219631762702360) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 9371909859828724056118) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300559) (lf 639585916427550728) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204713140443) (lf 137455328985108) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 7600842271574514024582) (lf 6863008536317934354460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702591025317) (lf 111061480046600) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401683) (lf 137452510576648) (lf 5973401683) (lf 5973401683)) (node (lf 3522857) (lf 909834887203684378) (lf 3522857) (lf 3522857))) (node (node (lf 84628054252200188107210772) (lf 7379517371482252951582) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 17248632852) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 7748515293456293724172) (lf 6241869901) (lf 6241869901)) (node (lf 5829855753602429288464) (lf 115462277578790) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 105014032031895) (lf 7896134297435675148328) (lf 105014032031895) (lf 105014032031895)) (node (lf 5637767237) (lf 10805379110) (lf 5637767237) (lf 5637767237)) (node (lf 66527500509225) (lf 1126015365093670926) (lf 66527500509225) (lf 66527500509225)) (node (lf 8855337954478412857360) (lf 134148338385000) (lf 8855337954478412857360) (lf 8855337954478412857360)))) (node (node (node (lf 1155085) (lf 9372026936926361485336) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 7822347338732888768584) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 74774709698568) (lf 14027448521) (lf 14027448521)) (node (lf 16980599029) (lf 111060741046294) (lf 16980599029) (lf 16980599029))) (node (node (lf 7674566190327676371080) (lf 7527172387765978988572) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101717107957911) (lf 801729253753634828) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060287959190) (lf 639588119879991308) (lf 122060287959190) (lf 122060287959190)) (node (lf 3457353) (lf 137449289089050) (lf 3457353) (lf 3457353))) (node (node (lf 49480036745243) (lf 8043681222930297585694) (lf 49480036745243) (lf 49480036745243)) (node (lf 1564735) (lf 945844442500841494) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 137448349679628) (lf 16980353229) (lf 16980353229)) (node (lf 7600761199080276983824) (lf 7748515314347014651954) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 1319065) (lf 7895990184446622285868) (lf 1319065) (lf 1319065)) (node (lf 4899512329) (lf 141300801765444) (lf 4899512329) (lf 4899512329)) (node (lf 17114734799) (lf 137449019981844) (lf 17114734799) (lf 17114734799)) (lf 6198808653873847435288)))) (node (node (node (node (lf 80273610948740) (lf 9297870665461944008728) (lf 80273610948740) (lf 80273610948740)) (node (lf 1384489) (lf 9371909855430677545006) (lf 1384489) (lf 1384489)) (node (lf 119860459298954) (lf 141301337882706) (lf 119860459298954) (lf 119860459298954)) (node (lf 68177774944308) (lf 6979633172) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 7526974222789667537028) (lf 7379454319987958022172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879653521) (lf 8855419056655101018196) (lf 11879653521) (lf 11879653521)) (node (lf 119861130453138) (lf 7748371176069194350600) (lf 119861130453138) (lf 119861130453138)) (node (lf 3416479) (lf 1098989369820086294) (lf 3416479) (lf 3416479))) (node (node (lf 30238650343447) (lf 9371900838335818137628) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 738678859104550926) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 7748308127873434304524) (lf 14564270233) (lf 14564270233)) (node (lf 3490145) (lf 882795694837497892) (lf 3490145) (lf 3490145))) (node (node (lf 33537051025429) (lf 7379481348182792060968) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 1157540563290570778) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 7231862345302922264590) (lf 17114587343) (lf 17114587343)) (node (lf 7895963147455695224848) (lf 1098989372907094084) (lf 7895963147455695224848) (lf 7895963147455695224848)))) (node (node (node (lf 40134926082057) (lf 9150395792063801491480) (lf 40134926082057) (lf 40134926082057)) (node (lf 101166412497032) (lf 7896044233139708969014) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912724033677) (lf 5534653800828964536328) (lf 114912724033677) (lf 114912724033677)) (node (lf 65978684325942) (lf 115462277578772) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 113809185431687) (lf 7527055294175667142684) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 1157502079175065608) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 801715508381892616) (lf 121510330785989) (lf 121510330785989)) (node (lf 3522841) (lf 738675009203240986) (lf 3522841) (lf 3522841))) (node (node (lf 118208171532423) (lf 6862963501421172195358) (lf 118208171532423) (lf 118208171532423)) (node (lf 138001528610971) (lf 137449759162382) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356763) (lf 111060069957644) (lf 138003676356763) (lf 138003676356763)) (node (lf 3391869) (lf 111062620192806) (lf 3391869) (lf 3391869))) (node (node (lf 990895282853224588) (lf 7822257249148155150376) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 1157559255659610148) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 909834886398377998) (lf 1810641) (lf 1810641)) (node (lf 9371756716550672252944) (lf 137453047988306) (lf 9371756716550672252944) (lf 9371756716550672252944)))) (node (node (node (lf 7379382255801213173892) (lf 7822347312344609701912) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 9372080996614564446262) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 639585921796259848) (lf 13893197967) (lf 13893197967)) (node (lf 139654890217690) (lf 7231817313704694988822) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 44531361898509) (lf 8043600157037493141532) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675520925874) (lf 1157559253780561928) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7986667603) (lf 1098953083654569992) (lf 7986667603) (lf 7986667603)) (node (lf 3522871) (lf 882790197279359002) (lf 3522871) (lf 3522871))) (node (node (lf 119307280507017) (lf 7379535385880762466334) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 141303619682324) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1126007668377944076) (lf 8389369941) (lf 8389369941)) (node (lf 7379382255796850196496) (lf 16778870822) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 7010483411371519295630) (lf 7896161319033439420456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 112163609419908) (lf 10805493798) (lf 112163609419908) (lf 112163609419908)) (node (lf 16980517069) (lf 1098956382323769358) (lf 16980517069) (lf 16980517069)) (lf 7822347307946563190800))) (node (node (node (lf 42334217805837) (lf 6715326497336932417564) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 9298113886230101524552) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 675614713446580232) (lf 16174948557) (lf 16174948557)) (node (lf 9445872513900345000124) (lf 82471291240470) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10403111059) (lf 8043681221830785957916) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552530070) (lf 945844441829752844) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 5973401673) (lf 675616911396077580) (lf 5973401673) (lf 5973401673)) (node (lf 3490125) (lf 111061680570404) (lf 3490125) (lf 3490125))) (node (node (lf 120407060603027) (lf 8043699237328807100446) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 1098966829831716886) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 111060204027918) (lf 6376087631) (lf 6376087631)) (node (lf 8855139796094808195088) (lf 1126007670928080946) (lf 8855139796094808195088) (lf 8855139796094808195088))) (node (node (lf 28590255439909) (lf 7527172396562072010796) (lf 28590255439909) (lf 28590255439909)) (node (lf 57729259970569) (lf 107762945015876) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089135) (lf 945840589646282772) (lf 2089135) (lf 2089135)) (lf 6862891440528599253016)))) (node (node (node (node (lf 11074117765) (lf 6715371531134182948888) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 9372026949020989390894) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 137453047652434) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028021) (lf 882803388063301652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046286980976582788) (lf 8043537106642709839900) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1466419) (lf 9150666042126304673878) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1125990075923202056) (lf 51132995625029) (lf 51132995625029)) (node (lf 3547567) (lf 9002956946363166375958) (lf 3547567) (lf 3547567))) (node (node (lf 47281013456919) (lf 8855419025868775440412) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622825) (lf 801729253887852558) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278171) (lf 7231817308207136849932) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408241) (lf 1098989370759610404) (lf 3408241) (lf 3408241))) (node (node (lf 33537050976269) (lf 9297942731852075089960) (lf 33537050976269) (lf 33537050976269)) (node (lf 499761) (lf 1157559254988521498) (lf 499761) (lf 499761)) (node (lf 778333) (lf 738668412133474318) (lf 778333) (lf 778333)) (node (lf 7379472327789397770256) (lf 9002956971651933814852) (lf 7379472327789397770256) (lf 7379472327789397770256)))) (node (node (node (lf 39585103151113) (lf 7822239225953552613400) (lf 39585103151113) (lf 39585103151113)) (node (lf 385069) (lf 7896107283534492270646) (lf 385069) (lf 385069)) (node (lf 13758931085) (lf 6567671468958578475016) (lf 13758931085) (lf 13758931085)) (node (lf 113643749955258445950812216) (lf 16778870804) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113811198697611) (lf 8043564128240474112028) (lf 113811198697611) (lf 113811198697611)) (node (lf 64324987412517) (lf 725162012505718792) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 882780300735184904) (lf 134705007206597) (lf 134705007206597)) (node (lf 3490077) (lf 945840589646381082) (lf 3490077) (lf 3490077))) (node (node (lf 7895918115861830975622) (lf 6862972508620426952734) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 141297579147284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407790235) (lf 137448349024268) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506557) (lf 97864454127654) (lf 3506557) (lf 3506557))) (node (node (lf 52228882915351) (lf 7822320299542938452008) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 141299189956646) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 1126007668512161806) (lf 2105561) (lf 2105561)) (node (lf 9371765723749927010320) (lf 134153975545972) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 7379454317793767399556) (lf 8855392002071987912728) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 8043708259921224646714) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 738665108095533064) (lf 5436465225) (lf 5436465225)) (node (lf 139654822838458) (lf 738672804811276310) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 82209907356971112272592904) (lf 7600896313666168111132) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638307680295) (lf 88520081440780) (lf 34638307680295) (lf 34638307680295)) (node (lf 7986667543) (lf 137448081244168) (lf 7986667543) (lf 7986667543)) (node (lf 3408193) (lf 1098989370088521754) (lf 3408193) (lf 3408193))) (node (node (lf 7969822190145161576584) (lf 8043618172535514284062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 725164212468531222) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 137452510609420) (lf 8389369885) (lf 8389369885)) (node (lf 7895891089861657165840) (lf 137453047005222) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 8191210140627843072142) (lf 9150548923247225389096) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5772001352) (lf 111062621102130) (lf 5772001352) (lf 5772001352)) (node (lf 16913400012) (lf 82465922400276) (lf 16913400012) (lf 16913400012)) (lf 9298113855443775946768))) (node (node (node (lf 41784394874893) (lf 7600770212876601507868) (lf 41784394874893) (lf 41784394874893)) (node (lf 3288702993) (lf 9298239987019668127816) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 7748308125674411048968) (lf 16174948497) (lf 16174948497)) (node (lf 17114816735) (lf 7748434234160559046678) (lf 17114816735) (lf 17114816735))) (node (node (lf 14161240211) (lf 7600977378459460927516) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 76974471839756) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 801717702841499660) (lf 5973385241) (lf 5973385241)) (node (lf 3375445) (lf 90167872634916) (lf 3375445) (lf 3375445))) (node (node (lf 120407194820747) (lf 8855392005370522796062) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 137449759227926) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 137448483094542) (lf 8523604055) (lf 8523604055)) (node (lf 6862900443329807499280) (lf 111062620749874) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 99517413531813) (lf 9372026947921477763116) (lf 99517413531813) (lf 99517413531813)) (node (lf 118761216090308) (lf 13557309544) (lf 118761216090308) (lf 118761216090308)) (node (lf 1974385) (lf 90162503909396) (lf 1974385) (lf 1974385)) (lf 7895909108658213191704)))) (node (node (node (node (lf 9597689991) (lf 7895963151853741735960) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 7822257255745224917044) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 17247944808) (lf 114912724082885) (lf 114912724082885)) (node (lf 138555110105268) (lf 1098976173398310932) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 43433863553039) (lf 6862963500321660567580) (lf 43433863553039) (lf 43433863553039)) (node (lf 3892756531) (lf 9372081014206750490710) (lf 3892756531) (lf 3892756531)) (node (lf 64327135158293) (lf 945830694041731080) (lf 64327135158293) (lf 64327135158293)) (node (lf 3457297) (lf 137449020653590) (lf 3457297) (lf 3457297))) (node (node (lf 100615582834835) (lf 9298239962830412316700) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341787) (lf 141300801323022) (lf 4228341787) (lf 4228341787)) (node (lf 121510733439179) (lf 6567779557548658819084) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506545) (lf 9002956954059747770404) (lf 3506545) (lf 3506545))) (node (node (lf 85837127663781805736280076) (lf 6863008542915004121128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 141304022646810) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729169) (lf 78072305205262) (lf 729169) (lf 729169)) (node (lf 9371720687753653223440) (lf 107760059220036) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 92919001325701) (lf 8043618169236979400728) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7896161326730020814902) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 630578721601978376) (lf 5436465167) (lf 5436465167)) (node (lf 140754200461528) (lf 134148204068884) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7600770206283894702214) (lf 8043591149838238384156) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702591025331) (lf 88519813152776) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098997070630109380) (lf 945866981549686792) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3473695) (lf 137449288548378) (lf 3473695) (lf 3473695))) (node (node (lf 7896026205551422750854) (lf 8043564129339985739806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 17247289364) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 801717706465624076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473791) (lf 107759119400998) (lf 3473791) (lf 3473791))) (node (node (lf 86440483642843358226989070) (lf 9150485872852442087464) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9445588753034933305504) (lf 13557047334) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 111060204830734) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 7600959357463881646096) (lf 137453047185490) (lf 7600959357463881646096) (lf 7600959357463881646096)))) (node (node (node (lf 10403045515) (lf 8855401009271242670104) (lf 10403045515) (lf 10403045515)) (node (lf 4228243495) (lf 9298140900131284402234) (lf 4228243495) (lf 4228243495)) (node (lf 7583965257) (lf 111059801374728) (lf 7583965257) (lf 7583965257)) (node (lf 1711438235534524476) (lf 7748371183765775745046) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 79724190736521) (lf 8855274910680699322396) (lf 79724190736521) (lf 79724190736521)) (node (lf 65425170161703) (lf 725164211797442572) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060287959250) (lf 6051171644292049518604) (lf 122060287959250) (lf 122060287959250)) (node (lf 3522881) (lf 945840592062660634) (lf 3522881) (lf 3522881))) (node (node (lf 50029859676187) (lf 9371783745845017919518) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 801729254424723478) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 1126015364959453196) (lf 14832853149) (lf 14832853149)) (node (lf 6346382602065745772560) (lf 134148338384934) (lf 6346382602065745772560) (lf 6346382602065745772560))) (node (node (lf 270361) (lf 9372026945722454507560) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 137450900168754) (lf 1646665) (lf 1646665)) (node (lf 138554572898476) (lf 945838390622994452) (lf 138554572898476) (lf 138554572898476)) (lf 9372026932528314974224))) (node (node (node (lf 86321394720901) (lf 8855148809891132719132) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703057) (lf 7896161339924160348238) (lf 7583703057) (lf 7583703057)) (node (lf 6040485971) (lf 693629111956094984) (lf 6040485971) (lf 6040485971)) (node (lf 1056895) (lf 909834886935248918) (lf 1056895) (lf 1056895))) (node (node (lf 46731190542357) (lf 7896134290838605381660) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 88520082243596) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 76972793430028) (lf 14564384981) (lf 14564384981)) (node (lf 3424599) (lf 7748434241857140441124) (lf 3424599) (lf 3424599))) (node (node (lf 6862900449933387776138) (lf 8855419026968287068190) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 141297579245594) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 7748308128972945932302) (lf 8523603999) (lf 8523603999)) (node (lf 7895918111459421437968) (lf 1126015367509590066) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 94569275629700) (lf 8043618181331607306286) (lf 94569275629700) (lf 94569275629700)) (node (lf 118761216090248) (lf 141303620386932) (lf 118761216090248) (lf 118761216090248)) (node (lf 1974481) (lf 90166933094420) (lf 1974481) (lf 1974481)) (lf 6198817661073102192664))))) (node (node (node (node (node (lf 1138823) (lf 7822131139562495524888) (lf 1138823) (lf 1138823)) (node (lf 3087335463) (lf 7822347324439237607470) (lf 3087335463) (lf 3087335463)) (node (lf 120410416439435) (lf 115455700910113) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528305913909) (lf 107756703236116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552835717) (lf 6641584557038233780252) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686313) (lf 9150548947436481200212) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 6567779555349635563528) (lf 119861130461395) (lf 119861130461395)) (node (lf 2105597) (lf 1126007669049032726) (lf 2105597) (lf 2105597))) (node (node (lf 46182978224149) (lf 8855392004271011168284) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416639145) (lf 725164211931660302) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 6567716507153875517452) (lf 16711885013) (lf 16711885013)) (node (lf 3408225) (lf 7748515306650433257508) (lf 3408225) (lf 3408225))) (node (node (lf 8043618172539877081226) (lf 9372062969021915398174) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 111061480194074) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 693632415859687438) (lf 14967038159) (lf 14967038159)) (node (lf 7379454313390888255504) (lf 137450899816498) (lf 7379454313390888255504) (lf 7379454313390888255504)))) (node (node (node (lf 22541666230281) (lf 7600842268271616311320) (lf 22541666230281) (lf 22541666230281)) (node (lf 828759099802157192) (lf 9371900851529957670964) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738507) (lf 16778535030) (lf 14832738507) (lf 14832738507)) (node (lf 66528440148023) (lf 1098986069003108372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 42884040736783) (lf 8043555121041219354652) (lf 42884040736783) (lf 42884040736783)) (node (lf 100067639189650) (lf 88520216551438) (lf 100067639189650) (lf 100067639189650)) (node (lf 102762974726248130400518164) (lf 7748434226463977652232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3424537) (lf 7748371185964799000602) (lf 3424537) (lf 3424537))) (node (node (lf 100615985488019) (lf 7895963155152276619294) (lf 100615985488019) (lf 100615985488019)) (node (lf 138001394393243) (lf 1098966829294845966) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356819) (lf 1125990076191637516) (lf 138003676356819) (lf 138003676356819)) (node (lf 3473785) (lf 1098968476951674916) (lf 3473785) (lf 3473785))) (node (node (lf 990879889489084556) (lf 9150404808059149271080) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2105535) (lf 90170758856740) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 801718805977251854) (lf 2105567) (lf 2105567)) (node (lf 7895990169053459496976) (lf 115462277759058) (lf 7895990169053459496976) (lf 7895990169053459496976)))) (node (node (node (lf 110512261177481) (lf 8855337958876459368472) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390243469) (lf 9150666024534118629430) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448463) (lf 6567680476157833232392) (lf 14027448463) (lf 14027448463)) (node (lf 140204713140411) (lf 16778182676) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1187857) (lf 7379517370382741323804) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 1157540562082611208) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 945830695518486536) (lf 48934106587159) (lf 48934106587159)) (node (lf 3391789) (lf 7748515301152875118618) (lf 3391789) (lf 3391789))) (node (node (lf 84628054252200188107210760) (lf 7600878300367170224158) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 115459526115348) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 882782499758440460) (lf 8389369947) (lf 8389369947)) (node (lf 6198790635077291409424) (lf 13556842534) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 105014032031887) (lf 8855364989270316662824) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 17247830054) (lf 117111747322053) (lf 117111747322053)) (node (lf 65978214719560) (lf 1098956382189453326) (lf 65978214719560) (lf 65978214719560)) (node (lf 7600977371862391160848) (lf 137455328985192) (lf 7600977371862391160848) (lf 7600977371862391160848)))) (node (node (node (lf 24740957921293) (lf 6198817663272125448220) (lf 24740957921293) (lf 24740957921293)) (node (lf 104465417232526) (lf 8855365006862502707272) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 137448080441352) (lf 16174948559) (lf 16174948559)) (node (lf 16980599005) (lf 945838390623125526) (lf 16980599005) (lf 16980599005))) (node (node (lf 7674638256168252850316) (lf 7600959364060951412764) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642841239) (lf 882794047046451212) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060220809366) (lf 9002650696090946486284) (lf 122060220809366) (lf 122060220809366)) (node (lf 3490121) (lf 1126034057596928026) (lf 3490121) (lf 3490121))) (node (node (lf 49481915793435) (lf 8855337962174994251806) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341815) (lf 1157540563022135318) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 675618010907705358) (lf 14832738461) (lf 14832738461)) (node (lf 7822122127965194256400) (lf 882803390479368242) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 1319057) (lf 9371729710346070769708) (lf 1319057) (lf 1319057)) (node (lf 7047094345) (lf 945863684692525124) (lf 7047094345) (lf 7047094345)) (node (lf 17114734767) (lf 738675003700232212) (lf 17114734767) (lf 17114734767)) (lf 6346382606463792283672)))) (node (node (node (node (lf 9463472261) (lf 9371657641756916432920) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 8855419035764380090414) (lf 26940786663461) (lf 26940786663461)) (node (lf 119860593516682) (lf 1157559258746617938) (lf 119860593516682) (lf 119860593516682)) (node (lf 65978550091828) (lf 134148203528212) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 7527046280383705464964) (lf 7600815248872875294748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 9298239993616737894484) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 738665112659066888) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 111060741701654) (lf 3449251) (lf 3449251))) (node (node (lf 47830836387863) (lf 8855401011470265925660) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 738668412871671822) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 675616916899020812) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 1126007669988556836) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069845) (lf 7822203205952626606120) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371806279240076607646) (lf 88521021653018) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14966972575) (lf 909817294212071438) (lf 14966972575) (lf 14966972575)) (node (lf 9297915697060171284496) (lf 111063828709444) (lf 9297915697060171284496) (lf 9297915697060171284496)))) (node (node (node (lf 21991843299337) (lf 9297969744653746339864) (lf 21991843299337) (lf 21991843299337)) (node (lf 101166882300040) (lf 8043618185729653817398) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027432077) (lf 5682227753418909384712) (lf 14027432077) (lf 14027432077)) (node (lf 69277219209270) (lf 13556842516) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 96217938927759) (lf 7600842270470639566876) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 725157614459142152) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206611) (lf 1125997772504711176) (lf 134705007206611) (lf 134705007206611)) (node (lf 3391773) (lf 801725399423041562) (lf 3391773) (lf 3391773))) (node (node (lf 118209782210711) (lf 7527046288075924013086) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001260109979) (lf 141304022548494) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 945832893064986636) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 945853783786012710) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 8043618178033072422952) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 90170758971428) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 7748515294555805351950) (lf 2105565) (lf 2105565)) (node (lf 7379517363785671557136) (lf 134153975529576) (lf 7379517363785671557136) (lf 7379517363785671557136)))) (node (node (node (lf 7379454313395251101828) (lf 7896134288639582126104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 8043681238323460374586) (lf 12684992677) (lf 12684992677)) (node (lf 14966972559) (lf 1125977981295116296) (lf 14966972559) (lf 14966972559)) (node (lf 139654890217658) (lf 7748326147769501958166) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 26939175854089) (lf 9371765730346996776988) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 141296371941384) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5839151127) (lf 74774710386696) (lf 5839151127) (lf 5839151127)) (node (lf 3359035) (lf 1126007669317468186) (lf 3359035) (lf 3359035))) (node (node (lf 828750302635278472) (lf 7527109338470707314718) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 10805493780) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 111060070498316) (lf 6241820701) (lf 6241820701)) (node (lf 7526956208386795044880) (lf 115455700910118) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 8191075032088930599054) (lf 9298113868637915480104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 116561655931012) (lf 17247944742) (lf 116561655931012) (lf 116561655931012)) (node (lf 16980517037) (lf 1126034056791621646) (lf 16980517037) (lf 16980517037)) (lf 7896134284241535614992))) (node (node (node (lf 24191134990349) (lf 6862900449926877265948) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288719377) (lf 8855401035659521736776) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 6567716504954852261896) (lf 14027432081) (lf 14027432081)) (node (lf 2089087) (lf 137449020112918) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 8855337961075482624028) (lf 12013723795) (lf 12013723795)) (node (lf 101167352135830) (lf 1157540562351046668) (lf 101167352135830) (lf 101167352135830)) (node (lf 8120901719) (lf 693631310173995020) (lf 8120901719) (lf 8120901719)) (node (lf 3539277) (lf 945846087204519972) (lf 3539277) (lf 3539277))) (node (node (lf 120409073885339) (lf 7822347315643144585246) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309039) (lf 1157559254720086038) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 945833992576466958) (lf 8523604059) (lf 8523604059)) (node (lf 9297861653864642740240) (lf 945866984368259122) (lf 9297861653864642740240) (lf 9297861653864642740240))) (node (node (lf 2953117733) (lf 7600977387255553949740) (lf 2953117733) (lf 2953117733)) (node (lf 99135754527527676485861384) (lf 137452108128324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1695919) (lf 84669374873620) (lf 1695919) (lf 1695919)) (lf 7379400274593406222360)))) (node (node (node (node (lf 13221601413) (lf 6862945483724127797272) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 9372062977818008420398) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495245659191222340) (lf 141304023105618) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 136905641074869) (lf 111062620192788) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1171471) (lf 9297915703657241051164) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 9298239994716249522262) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 801715503818391560) (lf 51132995624981) (lf 51132995624981)) (node (lf 3383707) (lf 945838393039405078) (lf 3383707) (lf 3383707))) (node (node (lf 47282624069655) (lf 9150566931048665137180) (lf 47282624069655) (lf 47282624069655)) (node (lf 16711622809) (lf 882794047180668942) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 7748326142271943819276) (lf 52232909905947) (lf 52232909905947)) (node (lf 3441009) (lf 111061681225764) (lf 3441009) (lf 3441009))) (node (node (lf 51129237020685) (lf 9371729708147047514152) (lf 51129237020685) (lf 51129237020685)) (node (lf 466993) (lf 88521021767706) (lf 466993) (lf 466993)) (node (lf 778329) (lf 1125990076325855246) (lf 778329) (lf 778329)) (node (lf 7600833256674315042832) (lf 945863681806843972) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 92918464454791) (lf 9297978751853001097240) (lf 92918464454791) (lf 92918464454791)) (node (lf 483373) (lf 8855337975369133785142) (lf 483373) (lf 483373)) (node (lf 14832738445) (lf 7231754255613330292744) (lf 14832738445) (lf 14832738445)) (node (lf 113643749955258445145505848) (lf 115455700910100) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 113810124955783) (lf 9371729701549977747484) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 675614719553486856) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 9002893888271801679880) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3359007) (lf 84669374971930) (lf 3359007) (lf 3359007))) (node (node (lf 7896026205551489900690) (lf 7379481342685233922078) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1126004373065261210) (lf 90170758299668) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675210) (lf 7231925394598193938444) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3539325) (lf 137450899259430) (lf 3539325) (lf 3539325))) (node (node (lf 34636696870927) (lf 7896107275837910876200) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 107762944606246) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 945866981952339982) (lf 1777825) (lf 1777825)) (node (lf 7896044212248988041232) (lf 137455329689716) (lf 7896044212248988041232) (lf 7896044212248988041232)))) (node (node (node (lf 9597722763) (lf 9150539907251877609496) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 8043735281518988918842) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 74769340989448) (lf 7583965263) (lf 7583965263)) (node (lf 2072701) (lf 6567779563046216957974) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 7822257242551085383708) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 141296639574028) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 639588114242846732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440961) (lf 111061010137114) (lf 3440961) (lf 3440961))) (node (node (lf 972878685320454280) (lf 8855274911780210950174) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 738678859641421846) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 945832894541742092) (lf 14832853205) (lf 14832853205)) (node (lf 9297843639466133225488) (lf 134148204068902) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 1318945) (lf 9298122875837170237480) (lf 1318945) (lf 1318945)) (node (lf 639048) (lf 945853789087875122) (lf 639048) (lf 639048)) (node (lf 16913399980) (lf 801723200399654932) (lf 16913399980) (lf 16913399980)) (lf 9371900831738748370960))) (node (node (node (lf 95117487743115) (lf 7822131141761518780444) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 9372026963314640552008) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 675614717875765256) (lf 1728595) (lf 1728595)) (node (lf 17114816703) (lf 801723204023762966) (lf 17114816703) (lf 17114816703))) (node (node (lf 14161436819) (lf 7822338307344378200092) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 141296640262156) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 882782497342128140) (lf 8120901705) (lf 8120901705)) (node (lf 3391829) (lf 137449959637028) (lf 3391829) (lf 3391829))) (node (node (lf 120409073901723) (lf 9371900839435329765406) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 141304022614038) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 5682272792713718054926) (lf 6376054815) (lf 6376054815)) (node (lf 7379409277394614468624) (lf 137452510920754) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 99517145063557) (lf 9371756733043346669614) (lf 99517145063557) (lf 99517145063557)) (node (lf 972891882211803272) (lf 13557047400) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1657395039200477232) (lf 882795691481792532) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 8043483061248158040088)))) (node (node (node (node (lf 10134560903) (lf 8855193843688383250456) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 8043618184630142189620) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432139) (lf 16778535016) (lf 14027432139) (lf 14027432139)) (node (lf 136355885252788) (lf 97864454127636) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 43433863667727) (lf 7379472334386467536924) (lf 43433863667727) (lf 43433863667727)) (node (lf 102816619602099) (lf 9372026973210245202010) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972254741) (lf 74774709846024) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490065) (lf 1098960780370280470) (lf 3490065) (lf 3490065))) (node (node (lf 118207768879251) (lf 9372026939125384740892) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840795) (lf 945844441963970574) (lf 3959840795) (lf 3959840795)) (node (lf 138003542139091) (lf 7231862344203410636812) (lf 138003542139091) (lf 138003542139091)) (node (lf 3539313) (lf 945846089620799524) (lf 3539313) (lf 3539313))) (node (node (lf 85837127663781805736230924) (lf 7379517376979811090472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 90170758316068) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 137448483241998) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7379481334988652527632) (lf 137452107661380) (lf 7379481334988652527632) (lf 7379481334988652527632)))) (node (node (node (lf 110511187370117) (lf 7600959361861928157208) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094009381) (lf 9371900852629469298742) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 630578722541502472) (lf 6375989263) (lf 6375989263)) (node (lf 140754200461496) (lf 7919697940) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 7600842263877932630150) (lf 9150395794262824747036) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 141296371286024) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269653364932) (lf 111059802062856) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3522847) (lf 7231925402294775332890) (lf 3522847) (lf 3522847))) (node (node (lf 1253401) (lf 9371729702649489375262) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 97867339808788) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 9002812825677532119052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506559) (lf 1098986069003108390) (lf 3506559) (lf 3506559))) (node (node (lf 86441664234464075638292494) (lf 9298059825442386935848) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 17248632870) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 137452510625806) (lf 66528037642313) (lf 66528037642313)) (node (lf 7822320286348798918672) (lf 1098993765719113810) (lf 7822320286348798918672) (lf 7822320286348798918672)))) (node (node (node (lf 13624270987) (lf 9298122867041077215256) (lf 13624270987) (lf 13624270987)) (node (lf 3154436111) (lf 9371927876426256826426) (lf 3154436111) (lf 3154436111)) (node (lf 5436416017) (lf 945830694041583624) (lf 5436416017) (lf 5436416017)) (node (lf 14020102025498824769596) (lf 738672809240461334) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 97316511015053) (lf 9150422815860589019164) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633159703) (lf 738678858970333196) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 6567680478356856487948) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3547567) (lf 1126015365898977306) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 7600959365160463040542) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 1157522970835828758) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1098955282677825548) (lf 14832804045) (lf 14832804045)) (node (lf 6420169578360718196752) (lf 137455328985126) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 270353) (lf 9372062974519473537064) (lf 270353) (lf 270353)) (node (lf 5436416069) (lf 141304022843442) (lf 5436416069) (lf 5436416069)) (node (lf 2089201) (lf 82470351585300) (lf 2089201) (lf 2089201)) (lf 9372062961325334003728))) (node (node (node (lf 112709673787525) (lf 9150296715071022415900) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 8855392031758801862734) (lf 11879702701) (lf 11879702701)) (node (lf 6040502355) (lf 7231817306008113594376) (lf 6040502355) (lf 6040502355)) (node (lf 1056893) (lf 7748515298953851863062) (lf 1056893) (lf 1056893))) (node (node (lf 46732801155093) (lf 8043708243428550230044) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 137449759145996) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 1098955282677137420) (lf 14564384969) (lf 14564384969)) (node (lf 3473751) (lf 801730900605157412) (lf 3473751) (lf 3473751))) (node (node (lf 8043492070650799079562) (lf 9150566932148176764958) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 801725399423000602) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 6567734522651896659982) (lf 14967070935) (lf 14967070935)) (node (lf 8043492064049366286352) (lf 1098976173398753330) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 98967322140804) (lf 7600959373956556062766) (lf 98967322140804) (lf 98967322140804)) (node (lf 972891882211803272) (lf 13557309558) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1974449) (lf 1098968476816801812) (lf 1974449) (lf 1974449)) (lf 6420178589958019465240))))))
set_option maxRecDepth 524288 in
private def p27676 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ec024845d14750b2e342868914961a1c52685b50b5e1804301900484630d342aa86390cc61c84110c72f0e5907b634586870baa175c02086850d12292c5248a4d0cf616bc1dd83af03da26a4180827b0596088431c87210e461a34347872d0e2e17ec2cd84610cc61ed41a680832095088611081e90d161a1c2ea85d70d0a1a2452585b507760ed427784f309ee13ec5228a3f147620e42418157209a00fc006807b1759088616586850d1629240f689a904f61a245258301008219ec2da83bb076a08c431c859d09f617ec41c871702ae1a3c01286c104410b2e34586870baa01043428689149629342da85af0c02180c51f84c108462fe2118c6850d16292413d868914960c0434385d50bae010433d85b907760ee439187270d1e1a4438b86c30bf6088423080250f6a020c07541ed8d161a1c2eb823d00821a2410682310c3a0ab40fa81ed175508c6342868b0d0e175c1da83af04622fac50d42318d0a1a245258687008229343028c1a80831a143448a4b0d16292434385b90b6a16fc51d80410baa186c1e383f480830104342868914961a1c526868b149217044d483b50bae0b2c50d8605096e2f2c81d8c24808312dc342868b14921a2452585bf147617044d480f7054e1a2c34383b9076a175c2ea81f5046200ec020800d00f6400a25bc6850d1629243448a4b0b7e28ec3438bfd0bae175425b8435078e27a2607c7250e6127a63438685149a1a245258a3f0c063fac4f444b78d0a1a2c5248689149617044d483b5075e12dc5f5c1f5059d1ab634a86ac896f1a143448a4b0d0e293450d8605181e16d42d784b717d628fc24d8b4c97fb1a143458a490d12292c2df8a3b0b7216d45fe83f4a09f07d41144bfd8d161a1c2ea868514921a2452585bf14760f1c30d4b5196a218cc5a54bad8d0e1a2c1dc83af1ffd2bee34586870bad27a634283af0b5e0eec0d688cf15f62d340c58b9513d22eb4827800d00c22ff2827cb4d0d0a0ebc2d783bb035a233c57d818b172a0ed4826883901f6286c1669047184941362da83bb076a054c00f81569fd72bec342904d1fd6233a826c5af07760ebc0d6504b835a233a7f5cfeb0d0a16d41dd83b5075e03cc07682cd02a62d3450d80fb10713fae5ca818b16992eb634285b507760ed47f58011147e055c07e883893d32bec34283b9075e2eb412a824113d141261d783a715d60cd2823c32f01e60aaa822c05d030d410e34586870ba94106197817ca07f070c0bf503d8b7216d400b800f07fd01f603e81aca0771a1c342864d0a662baa81cc0f5206f01740065035857207ca0b9c37f02e6074a454d03506860cfc4545035913a0d2c47050338d0213bc2b5859ea06311ac59e502f874e169c0e9502d80b2023a815c1e3035140a61ac81e302da06a2813c4890a71409604e809b0ffd060e28284ba8303060c005818092bf11942c08b3912be16f420090238a0a0f42810c3c70abe10e259cc5570ab20f4259bcb39166e0ef280fc40108a1209e4028099104d27fe36a839c92bf1194228493792be027404d893692bf257c04c89fea027404c1ce501d83ea08c280dc0590115406634a8710a02f1a3c391498b93520ddc4c546c78e5e1b1a80ac1e30ace02240d546f78e5e1bda386c6930e1a167a376c34b0aa2091420d86c90e1e1bb2809c6d30e731cec39c5011880214e2570c47701f12b7e5708adf0779400e143835703ea09527f8c1e502aa16d41de42cb83ea0d5c1654fed8d6a091434986c898030d5c14383bc829f07940a741cd83c2073259ec3c707fd2cee59d8b3d077905560f2815497cb07841bf81cc8d9f1cec36746738cfa19ca5c2c72f0d5d1bc639d86f082e316bc2d383bb074e05c429d80f103a12c862d785a701ee03cc29d4aeb9fe22bac5c88b990d0e1a14326868b0d1216e42da85a707720ebc5c4852f0baa175c8018429171a13741fa8b8504aa13341f18fdb14e218cc5ca4aeb96422bac6004ba5803a02f25a2c6270b8a0f62595c0571fd92bae59085a71fe21a1c342864d0c9e16bc29c8bf916561a1c342864d0a26193c18c8b2117f21a2c5fe86330baa175c5d2825115d63ff45a24ba58d1216e42da83b9076a0ebc1148ba504aa10d41fa8be507c626f2595c6890d0e16e42da83b9076a3f6c30d861d096208a4240829f07ea2f945d283e3136e26f4313899e96431a1c342864f0c9a144c5908ffb16552ec60d78168952b1a2c3448a9496572cac18c8c1d0476081c11e8bb096571a2c34282570be610ec226900704be2caa590c6870d0a1934297864f06321a2c808825704be17cc2268b20a0231a2c34385d7201f08f411d4bb1841a086410a8acf1762403600881fca017004c1e6500980260032523c68b0d12170c2e28a46952b170c2e28a94a00f13341ed5005897628fa801c68b0d0e3fca800c017084a0f427ffc2550bad3ff60c581669ff7133423f4ff9803e00327fbc01f045d3fd6302829a9fe7108c2ea4ff18d0e1a141d783a70662193a7f7c21504113fb600b800c9fd716d42d7801909813fa60c581089fcf0b5c5b94fe58962186a7f1c2d905393f8615a829a9fbf037400e8057017d3f763148a169fb71a2434382c30c392e965d2821517f13f6618f829c9faf03bc7eac02100193f4e0c580749fa3015c7e7c01d00193f3614f861c8bf3117413d85c30bf1) (q (ReplayFast.packedGroup 6 0x1a2c1718039015602b42f940398d0a1a243458aa10b720eec1dc83a701d200e401b86e3164a2f1c366c26704be2852171c6850d161f7436685a7003a0e9c1dd801f03aa26140ce88650772099c50a809905c62c12366c6cd07720ed411746fb87720e9c13346cd833a1b3436085b90b6a0ff2366c6850d161f744ee8279033a219401380010d122a8418184fb03ba019400e801f00aa1b3406d869b0d1e1a9c17181468d9b1a1434585b90b6a169c22c90431506114421283f48d9707740a480db0d271a9c392869a88bb16e42da83b9076a08bc1fe86c085c71a2c34285b50b4e0ed41d384e505e22a64088804085c31a4c37d419da09a1ed40ce810b0d161a143438aa30d122a8433d811b0fbe047c08e80ef01da261448f8a99008213bc31382fb06e22e645ed815b1fea298431a90490e520b8c34a86cc833b1f843da810b00ca1a2c34286890d0e0eec1d783a7001a015c02c805b08ba40bc48f8985118624ac1708041033a056c5308fcd0661067634386850d162a8c1a6855503b619ec0ce42e18d0e1a143458aa3069a15540ed867b05c206760ce86b50d261cd432f42e186e21a14344868b15420bec3438aa3069a155433d85af0b4e0ebc1d3815d02b62a7c530853d06622bac14a865f05c21cac39d86ca92571a1434583bb205e26142d785a7172a057454f853d15d62f2a461c6850d160eec81789850d0e2a8c3448aa10b6a16bc2d383b5075e18043018605152228a425d82cd118604f4246829f0a7a2984575815b16f9230e342868b077640bc4c28481153e05745c447e18b6a0eec1da800f02ad1f7e2d783bb075e1ed407681a888bb16bc1dd83af08b91ed61dd83b50b6a054a3d6c68b0d0a16e42d783bb07720ebc21c840500be01842018a9f01ce06ac8178a830fba247c4c2809b02ba2c223cec4cf15311aae38786aa8f230dc41ce46e5869a067a165c605059519665ec8bcb076a0e9c5b782e90cb11b8e34586850dc616fc37246e38d161a143718a768f031adc38247278b3e1a7635387250e111a46348869c8d6f1cec35b4723981e1be238cc14904e2067a38bc0eb0fb91b962e289dc8dc717044e046c18d161a243428aa110ca277453b85c5005a2b2a350cbdb1fce2f3a32cc2d7008117ee34a86a088bb01640d442778b720eec1dc804701d509c6357872f0d4908c634887188163180416740a9802a0b3a040c10b0082043405882f90d161a2434386850cf616bc1dd83af015218041388989130a261c2df82310c72220c39181ad0d1e1c5c2fd827704fa24cc040878084e302a4300810b00820434058811105f216d42d383bb074e07540e886c102d6117407982ab02ee09c4272848c88bb042c02083b5075e0b2422e805d04e203d4006801d15822afc16c8ace84e31a2c34486850cf616d42d785a7097213841df8a99153616fc31c83ef0e4e1c6c372416b8d121a1c30e40a98216010408680b10222169c1dd83a7015209c40b581d484e31a2c34486870d0a26244c2898712ee16fc3018c1a82d70104085810d022202c405486850b4e0eec1da83af074e074413880f302d60b3428c890d01f6289a28cc0ff01fa230a138c3a70b4e042c1dd81d100ba01041da83af04e20b3c22e800d003a2afc16f8ace88bb07e457d42718082042c0868111016202a41d385a70776074413886890d0a117454980ff1455117608586850cf616d42d385bf183619642fd87170d1e1b8c1f784a309ca2a2a138c05d0d161a2434386850b5e0eec1da83af15462a84548860301fe03f45668a29123e007416781ad02d6005400640b18d161a142d383bb074e117422f8455130a1f7454180b103a902a62da85af098212ec17c868b0d0a16e42d383bb07720e9c28c80a903aa25ec4c2848304ee09ec13e893312561e0407480e700ee003c057c037001902a62da85af098212ec34586850b720eec1dc80af12f62614241827104fa24fc3c080ab01520034595801301d502be2da85af09820efc25d868b0d121a142d383bb074e074402e80f513520fbc37286910e4e1e44550827104fa285c05787de8f2316d42d3868b0d0a19ec31c86590dc3139454c46598d0e1a14138827704f609f432c86050fc202bc50c46598d0a0ed41d78659015e1eb43ce8beb0f21196634283b5075e27dc4f38beb132d14661df85a707760e9c32c851903a9196634586890d0a19ec4c289870b7e0fbc2fd86e30e4a1c5a28cc09708ee0efc17c81dd0d161a2434386850cf6169c1dd83a703a2056402e80f513520fbc37086e30dca1a5c34786910e021a6c38b872701b217ec3ee8aa315422a643da80b10c72120432c8a83153e15b428c49a98d161a144d485bf0b8a233c4ee49a98d161a243428aa10b86277c467c3b9076a08a411780111f9d1ed604b82f903ba1a2c342867b0d361b5c06c839d0fba0dbc0578a148d8b1a5436247158b6a0eec1da8153209a1b0e077800c8d831a24343861a8b3b03b400644b7878e13020f6c061001901ee03d800c80831a143448a4b0d161a1c2da85af0baa07b402084f309ee28fc51d83c709710d1e13e84610bf50b2e1a38662808307b434586870baa175c34285af07760ebc1658041119e02240d6404180821a143448a4b0d1629243438a4d0cf616d41dd83b50aaa0d3433182310e5a0e5c18083030d1a26a441c871502ae) (ReplayFast.packedGroup 6 0x1b8c5b58af7003e062c0278b9101ce01742ce40cb83ea2bea059c6850d161a245508b51019900fe01e868d0d0a1a2c0668601007e032c342868b0b7200f43469043016a2a442da8b3c807f1a2c34280b5152216d42d780b3007e1302066c68b0d0a00f4346872d0d0e2a8c1a685550cf6198a059c6850d160eec1da85b502ae219407d8a290b720ee401c80eb0fba29dc36080b303ea019c4fa40cb94ee1a1434585b907720eec01c80eb0fba16d41da8157156600a443240b58d0a1a2c396868715460d342aa8689154219ec301866281671a1434585b907720eec01c80eb0fba16d41da8aad0052055c4324049859628a201ec6850d16076c01c8689154216e42da83bb07721a9401e886509f60c0c0a38145004a03f40758a910fba00a453b83ff007f0f1c821403d8b6a0eec1da81530e4200e434286890d162a8433d85b907760ee406a8a9909de00f43ee80eb037e010c4ee830115ee2d2c31b818b019900f634286890d162a8406a8a99019628a4067803f060200f44ee403f8d0a1a2c0658a2901aa2a6436a81db0d0e1a143458aa3069a19ec3908689154213bc067839d0e0e16d41dd83b5075e055c0248011007e0b3c3008638809341341da86850d121a2c55084ef0cf60ebc024800d0e2a047416686010c69012634286890d162a842778687154615540ed867b0b72169c02489850aee0dd42cf8a1508b2410c54180b508061142024c68b0d0a169c1dd812100820d9c1b78a61142a02cc0b9403d87760ed42da8157004a413434286890d162a8427787070d321a1c551855503b619ec024803d14ee117c2cf903301b215dc54f8097130a046c817817500190356342868b0daa1a1c551834d03b61a24550867b024604944c2804105f60dc41ce86850d16032c51486b903b600e43448aa10b7216d41dd83b9076a055c06787dd01ce06fc04b8b4b15ee062c0de40cf80721a2c342827904ea277480189f481971b5435c86a50d0e1a143458aa3069a076c01c8689154219ec2dc83bb07720bf4171886501aa165c27784f7153229dc3da8123024a26140208371073a070404b80e70fba033c34586850b6a0ed41c88279019627740e08049130a048c0aa40cf8d0a1a2c3448aa101aa13dc53b84ef1532165c35282e310ca0bf436a86b90d0e2a8c1a681db007219ec56d8123024a26140208371073a070413c80cf13ba012455640d58d0a1a2c3448aa10d4a0b8c43282fd0d0e2a8c30287210d32076c33d85b507760ed431a8639023e04040ab904d02a62a44012803f023a00340b581bf0fba117406a80da88bb00e4345868508be410c53b83c70f590356012868b0d0a0ee41d3827904de277450a804914ee117c06a809704cd06fe02180450dc505ae1dd83b50d0a1a2c3448aa10d4a0b8c43285b5023e054c17e86871546181433d87210c6a1b5435c834d03b600e42dc83b90316033454c8123024a26140208371037a0e7404b80cb02d5033638386b90d0e1a143458aa30aaa076c01c8689154219ec2dc83bb0772189c0208121130a15dc2cf81bf012e03340b5c0e70fb9047634286890d160474550411f8d0a1a243458aa10d0e2a8c30282ad02d62d3208ec11f023a2a643138040807f00fc01e86e285c70bf40ed84fb01f6051210ec1dd0aaa03ec37241a983ba1c620cec6890d0e3f92094c0ed024f016400640ab873a051c36b80798e4a1a9a03bcacd02822d3201cc0390d161a143448aa10d3602ac03b800d01da01e44c281270252010454c8627179e2bac61440798d0e1a143458aa3075e02ac34d803900ee003407685af077606a448f834d033a2194171860101de042c3448aa1060613ec0ee867b07720ed41d380790d1a1a9436a8721028e18e4012822f05d62774020821d0f2101e634386850d162a8c1d780ab0d3600e403b800d01da16bc1dd81a9123e0d342aa819d10ca0b8c300867b0e5a197a03bc68b0d0e1a141dd83b9074e015c02c845d04ce40bc50a898501321f7403c80770bb90b8e34386850d162a8c3448aa10b6a16bc1dd83b5075e03bc07880ed059a12ec0d48a29152214643028b4c81571a6c01c86850d16067443285a707760ed41d783a701560b8c22e800d0e52196424186cd0599120e34586890d0e1a142da85a7076a0e9c7ed82e90c3601040888a990906137a32cc68b0d121a1c3428a290c3a1a1c342868b15461a2455086050b5e0eec1d786588e531a14345819d10ca02ac171845d00721a6c006868715461a2455085af07760ebc3948a290c0a1cec32ccb4d0cb203ec07981a9123d1cee0ce80ab0d0a1a2c43282e308ba00e434d800d02d61ca634586850b4e0eec1da83af074e0b24366c2a101e601040e8810d13091a6e0ce83b9076a00540078227207a1b0222ec05700b22c4c5758b2e85c702ac01c86850d16067443285b90b6a169c1dd83b9076a0e9c04b81d5130a04340d8804105d21174171800d002a003c00b822707ee1b02171c05905c62df222ec68b0d0a16bc1dd83af054203cc51481a9166a03ec48f42e38d161a141dc83a7012e1b32055cb5b0d161a141dc83a701561b3458240ab96b60674055825708ba00e40ce800f01ba034e025820d040d02ae342868b033a285422e80970d0a1a243458aa1033a219418184fb03ba019401280dd028e1f74353826f0d1e1a6c06940398d0a))) (q (q (ReplayFast.packedGroup 6 0x11342f9840f04ae177459086370a6201f40bb8bd30b6a169c26e865e8ad71a2c344856b148e28dc2e08a388cbf30a410582d105be2ddc32cc021027918de1c8844d081e1774590868b0d0a17cc12b83af074e0cdc15582d104162f4a2eec44d17a61a2c34285f304ae30a45ef859d85b2082a2cbc6a105b20b7c5af456b8d161a244d289a70b7e267a28cc3910b7216d41fa83fd0026046a27bc39107720ed4114822f03ee046a277c0110235138652089a30b82290a269c6890d0a1b8c4ef41bf8d121a140df84d30c4a188c4fc44d38d0a1a240df80410c4e283225bc02103860312241ca31146617044ce43bb8b7e275203ec391077616bc1da83af074e0aac17880210386003405e807d02f911761c885b90b6a0fd41fe83fb803a40221fcc01707990e461c880970d161a1c17d83f9019d0e461c8805d00be2efc575839100be30121c8c3910d161a1c58e83f9880617521c8c0cf00be01745df8aeb18090c063d087c7013e1de217dc5b90b4e114406742e9926e1ef202ac1b1014d014e02a800100a50b8e0ed80fd05fe052213bc02904ea019c36542718512039a0dfc9fb1fba282a0dec475052203a20d6c3f90b660fea0cec463203d066e23585590b7905ce30c85610cd905c60f181ac82d703dc2464155869a1982092c4ff0b0e11942de4123804202ea090c59f0f02070208fc1db0692019c0cf411d860613ec2cf869d0289046e00f86c281ab109402d808c81a303d409340cf8d0a1a2c37d85f2819b1c3c34f40cb84fa118406b40b58aaa0d34331819b01671cd4058c70f0d690116022891b11c605844414045808a25740ae8a5e81032e7418f8bde80ef1a5435f404980721a243428a630b8226c2022c15f02b6260a01ec203178d00e634586850b5e0eec1d78039007a06b448f403da0861a14344868b15420ee41d383af076a00f408580491fe221942dc83bb007203ac3ee80450d0e2a8c04080770c0618145488a29204229dc3608029155a019c5f589f480ef0204342868b07720e9c1d783b5007a042c0248ff100ee2192040c5b9007201142d784390d0a1a243458aa107720e9c1d783b5007a042c0248ff110ca0c0c27d83bb01d61f743438aa3069a15540ed867b0b6a169c300819d0cc61cb434687070e4218d42708a9909a2134c5778ac701a2167a024c045007a042c34386850d162a8c1a6855500721a2455085b9076a0e9c0128049152202c4066886509f60c0c0599043204229dc17880808167076c06540b1807a042c34586850b6a169c1dd83b5074e05640e8898502ba02cc54f4049808a00f408586870d0a1a2c551834d0aaa1a24550867b0b6a16bc2d383bb076a0e9c30184f3009205640e8898502ba2a7c29c84770cbe1cc434786f9094a03f405840498d0a1a243458aa10d0e2a8c01e810b069a15542da83bb076a033a022c03d02161a1c342868b15460d342aa8689154216d41dd83b5008a056405a802500922a44067c0b109e6076c18180fd01970524138819a809302d4022868b0d0a012454f853100c200f42da85af019612e4085868b0d0a16d42d383bb076a0e9c009800d003a075426f89851532043c05840cb8a6a042c34586850b6a0eec1da8b2102e2054c4c28865021a035402040b58d161a140228159016a032c54840b58d0a1a243458aa107720e9c1d783b5007a042c7f88865060613ec2dc83bb007203ac3ee868715460d342aa81db0b6a180c07e80b503361a3435886a50d1e052437c8029094e29dc1df83fe81971a14345803d008a012454f8531019616d4818904281971a1434583b9074e0ebc1da810b1fe221942dc83bb007203ac3ee85b50b4e29dc0148ac709be1e72024c03d02161a1434585b50b4e01242b586e08093144c0228061031201240c280f3019d0126289804500c2056401e810b00721a2c34286870b6a16bc1dd83b9076a0ebc065811b02a6012443280fd1522103421184c11fb63ffa08dc3af074e0cca024c03d021600e434586850b6a0eec1da815315ae012443240d5876a0e9c17440cf808a056434386850d162a8c1a685550d122a8433d83b5075e146c38086970e56197c3008605059a28a2065c5130d0e1a143264045807a042c34586870d0a169c1dd83a703a226140228a9f02ba19345ce40498d0a1a243458aa1060613ec3438aa3069a15540ed80390cf616e41dd83b903361abc34686a50e0e05242cf802501a21c5a022c03d02161a1434585b507760ed405886850d1601140248a9101fa2cd2022c6850d160e9c2d3803d02160eec0e88985036a032c54880cd10ca03f402240cd807a042c3da40cb8d0a1a2c01e810b077616d41da80b3809202c60a9886480931a1434583a70b4e00f408583bb03a226142da810f1532120427040458d0e1a143458aa3069a15540ed80390d122a8433d85b907760ee430184f30cbe1cb434686a50e0e167c82184011506116422a87dd14ee03ac13b8045004a27744328301029100fe24084b8807b1a1c342868b15460d342aa8689154219ec1da83af007a1a34396803f0596198c0588a28807f410c34586850d0e2a8c3448aa1069a00f4346872d0aaa19ec33186031522180401f85b50b5e12da01fc03d0d1a1cb434386850d162a8c2aa8689154219ec059803f0196012201fc03f002200e434586850d122a842dc83bb0772) (ReplayFast.packedGroup 6 0xf02264c3e109920f62313c3d90c4e172a392c4d50c591c6e10c82088e33123c1e2471789620f4238ac2df05b235e2385c70b09151c4628f85270b791c3e25884890e1700141e841a1834205f2384c2ad05311c1e1ee83ca834705fc0f181a30b791c1624e847a8e070b7c08c4701842607ba37ec25f0df70b7c10546f985ba0b4c1d346f38cda188a375c51308fd1ba61ee848f079d171631685c504111b9e156831905491b961ee86d7079d1b8e1f183d88dc318b4315867d06e61a7e34f86708dbf0fac1ec46dd891e0f42307c6330c1d1b6e0a081168db3070c09146d7891e11ea196c32505510c9e193832c8dab0adc14c46d388de03a2196c32d077910ce21983d08da30e140ea46cd879e1b0e1ee83d88d830f941ec46bf893212746fb46b99e16126c6ff46b5843607ba357c20d03dd1a2618c86888d4f126c23d4073819201ca350c49908f51a7e386873e8d3b0b0c34a449185f612442cf469780320f4234ac32f01e60aa2347c01904011a3602e80ed1fa91a2e07782aa8d130ab4154466f8bee08c4311462f8c5e11fc33785130ca900f6030803c84ef117c13b411d83ba047205ac1db01691a1e81288268b8301842e042e389ea0b8a0aac67f02a90b2e34082ca8d0b076c372467b861a300231cc6810c7106660ed8198833f076c0cf46718cfa19c231ac6810c69197633f865c81b7077c06d40d783be035a0a4c1dd029105160ee8144828f07740a346638cfe198a32dc67f0cb5198633f86608bef1a0c2fb46798e1e1b9a336c71b0de5197e38d86ea8cb31c9437e46438e4a1be2320c72f0e0518fe39786e88c7b1cbc368459f8e22167a311c70b0b3d17e6384859e8b731c1c2cf45b58e0a167a1cec6db073916be36c839c81b3077c06c41c183b207020cec581033905ce343817284e3079c13840d5802e03522d3c019079d032e0ef80ca868f1a0c1a345978a0a40c2075c1e701d503960f380e481d3079c07440e783ce039a0d3c1e3034d06960f181a48357078c0d541d583c207520e8c1e103a115ae34185f882af07940ab415183ca05420a9c1e502a51466344864289c31a2432044d38d1218fa25bc6890c79073e0f081ce83a707840e944838d0a19e21dcc6870cd906f60f381bc876b157481443af86ba40521d3c39d0b3e406436e43918da60e7217dc39d0dbe1b72040c1c3017901f602b80dd011d012607681c32089010602e84b6807b103c0bb80c4807713541ed40398076120c01e83af074e0ccc01c807d012e16d42d3804905f61394020808101ea197a01ec03d007203c42b54041874e0ed417586890b6a169c2cb84e5008228b43118a32819f252404d87b2807700e407b803d00fa025c1c885b50b5e169c1dc83b50ad608a411784e51fb600442468489001a00ec26083cd033a033a241c0390d0e1a141d783a70c9e19342998330807b00f403e809705f6134c610403d807a012603e809705f6134c614403d89060e9c28c83b900fa025c13380390b6a169c17d84d3007a1964040403d80fa025c17d84d30a3216e424183a70772099c01e8049074e0ed417586890b6a169c2cb84e51466188c2704483874e0ed428c82eb00721a2c34486870d0a0ebc07880f50b2e0cc432780810905146603e809705f6134c01c80f707720e9c03e809704ce16d42d385190cb3197c01e84e48a3300e407b83b9074e01f404b8267076a0ebc19b82ab05e200f628c803d04be2f4a312c6330c591706298840e89a700e434386850a5e19321ddc09d013e1df201ec689007900e601c807d012e1a1c34282fb0b72193c269807d012e0ee41d3826707751386345868909c116e63438685075e0e9c19983310a6a1932269c4d3185115ae1c883b9076a08a411780111ff114661c885b90b6a0fd41fe84f780263fe21ddc68b0d0a17cc0dfc43b07b500e601c807d179e097c1dc83a7012e099c34480cf183a10ec1ed868f0a320eec01ec67b0d1a264c2df898c807301f42da85a709ba189428c803905a20eec01e81bf09df097c10541bf899a2f0a01ec03d037d0eee1c883b9076a08a4277822e837f01f45e38659041500f634483bb0b8100e628c80ef07720e9c03e809704ce06fc15384f70cb215ac01c803c8cb3097c5e346258b6a169c26e83b5074e0bc41dc83a700fa025c13381bf0cb218947ed825f0b6a16bc25d868907720ed41d783a7178e2f0c5e586971675189603e809705f61a2c34385d70d161a1c1dc83af04aa10a42ea44d3899a305a1ddc68909a62a541dd40398d1200e431286290d2900f634486850d3a00e401e89c08d3b18943148a708b83134c53885c1136d1a6e07a85368cf71a2c344867a8c6f008431b468f8cb21a3a34bc49d0c662a1a34aca9513a9196626684d516cd134e34584d288bb133c1ed407d80fa1a5434286870c9a144c327845d065e2bac5e786590a5e3fec5e146598d0a1a1c327832f15d62efa22ec6850d0e1934289864f072216d42d383b5075e0e9c175833102ee05e4299845d119e137434b856b0cb2165e2cb8b5b0d420b6c5da4697983a3fec60646958d0a1a1c03e864d16262bac29a82fa8d1f304c2678b7289a7274c54a8a6e80731a2434280390dc6134c2e18a788d1b17042e18a048cf728444c885c51405197e298848c8c6f03b40e1813c8bbb130c1ed407d980a0e443458685165e)) (q (ReplayFast.packedGroup 6 0x198a4ccc7af03c6000c00281e1166605fc29a8b5290e3113405e47af8f522b7c3d78015001e21c40f281e30fde266408083c2933326645bc8abb173e2df610c8ba696f3079c0f183c103e61044555c23d0121266601a81f1157521c65618ba1006a084c5db47af8f52003c56f8005000207840f287af158605040138b6102660b441048bb68f5f000c00080050f52005400787af03ce078c1e084110786024407f823d03e51ebe1d981e3076e2aec0138b7d157605045ab802707660edc07d899903ca078409983b303c60eb41db82c9053e089c0be89ab124a056c5bc47a995be07840f18ae7172a1ea44388b9115a91ea60f381e30f5e1ea43b147af972a1ebc5558ae30f522e2416882049557079c0f2820d004e014c5554b9583c607943d487ee972303f41e147a98f522b523d7c0010006079c0f08b908f53079c0f28b9500a62aac57187a910320864579403f8b6e16c401f47a9972a079c0f2805315562b8c56f801b17321ebc07e80fb0f52267e01382088f5316dc1d981e70b620e943df87a909820b0c17547af83ce07944cf8831004e1eba5cccadf15ce001400085b703c216c40f282d102662b6416b814115ca0a9c16184c115f2128c4204b9595c6001400081e103ca2e34168813315b20b7c57e4b9184ae026405d8ad2971b08341044b8983ca078c3f781e110e200140008133118e043456c4b7d844e223256fc013002e2aac1d283b707660eb400c8adf16fa084c5714b7d8026005c5558ad516fa05045c44999844e26625c4c001000a07940f0801715b204cc168820915c52df60098017006a2aaa5bbc4a316e70fb41e140c3802a094410040c18182001c0614b6f80ba070c02480ed16d705f42ae817096d3012c028847304e12d9e5dd82df16c52d7e18281fe8d270c0c27d814709cf1a4c06c44e389ce168c2714b5b860e0a041174b518b2207525a6c01f02790fe607b8b4d05562f941bf81d309b60fe25a6c0f7070a04bc0e983f98b0a12321adc42507f1093612782490675091e123824d067505ce1ad8172969711342054b35899e11ea597c015085209440474b25871a16440e94b2188d203aa58ec3e507ad2c6628585070b4d2c4e1c08482961315fc1cf84ff09fa169a582c01907a210344e085050b02155c232839e833715fc0cd4afb8ace05c257bc56302e12bbe100830d03f92bae008822503fd2b6e0048021091a122c56bc4fd09c92b3e0648032959b0f947b34acb83fa0d5c0ff4ac787ca0f02560c14100692afe1f183c2956714bc24645898c9616220cdc4ff03352ab61a9816f2055162e1838aa2825f0e14097858b03a92a8e143835106752a8625183c2953f11c41fe4a9b9662062c5aa4a9988220f1254ac33302f920260f381e103ca213c3aa809b10112a4e00c835b0b9a05cc1e84a918bae17641ad8565077104a600f8128950f13f42c3839e9507001400083d9006a0824261813f05a204e253cc52f081905de1bf858502ee074253bc2d7041129c61ae902a94c7017c2064a618a02146252fc31509c10bde1b382f713fd29362aa899b84421982059c0b30cc116262c483870905227e211840a8f2b227c034806d0f29227e44f806b0ec5221e14880ea902708642e5413b9026266c07e8886826f04dc004813a949714bc206800b0915257e21a83f8923715642af848a8e23024c046828901d100e601c891a834700e40d1467b80721c42193c039064d066e01c819a824b00e409245bd8072257a1dec0390cf50e7e01c85bc867700e41de433986720e7c19d4a4980c20cc2512c5130876103a48cc4110876102a460c919130120be512882f01fa2302470c15d11c1291e10681fe948b0de43384a4385b6290a520c57d06f20e9a436c879021a1fd23f5c86d021e1faa51fc8f912da056c529493181ea14cc0bf492d90d224c40af892c947708641034a39803207f251bc343074d271649389c501361e32519c2d70531020602e8080923329740ad891880fb003c03e4a31a02e17e2516c499078528ae0d78257018928a603085310819286e02d84250815286624783c2942f08541034a15857207c2508c21503dd28361688a0b855a0a9a39ec73d0bed18ae319862a940b08d40f749fb844216e24fcc29f04011cf6118873c93ef03cc19949f580b610a420549e987c60f5a185c30b0a31279e0ef86230bf21a4403c80d9072e05224efc5570a79275602f800c938300641e649b18712074a4d4cb17163216f24d3c0f10911269629980f5091526760628993817a0a0e14180ea85db0c14176499196d62da41de4989827a04cc2818156930f08844ff498585b208224c1c2df041125ee2618977891e12224aec4c3091e121a4a4c53301ea123249fcc37126708641f586278c4e0822495c3ab07620b3248fc2db0539246e1ab827f0779238e5778aed0779233e5c68b8b0779230e31985ca8c331864329488389321842432c2d905311836319860c904f1264707432d857e0cb23f0c2ad03fd1f7e16c8209041a1c240ff47dd85a208223dac3e519051ece15d82f08e07134438147ad899a0f623d0d0130ce11e76186822e8f230b0c1534781858a07fa39fc0f705551cee63e831f192d025616d8fd88123025400180908e5f0c2c27046cd81ee0aa2179c48b090e001426186cc85df0bcc1d082ee8e5b0c7c7f1472987c6) (ReplayFast.packedGroup 6 0x28fc52b8145804a2cf2058c1e70f72079441e821d13d6019c13a8601032207844aa80d30b6e075c08f81a90d6202c40138079135e051452f81b3122e1a041ce425d8d66245c3018a570c0a287c0f2883d060609740f387b9043a27ac03382750c02064406985b707660eb42d882cf098207a41e38245149e13e436446b38c0216dc1d984e084bb18042db83b314a613d40f387b908b608744f5806704ea18042db83b3075a16c43028603143e295c16784c103d20efc376421d8c02079c3dc85b707660eb41a288c1023a09e44d784e1122e18145f58a1e823b0d1446081e70f7207844aa811d14b21744529845b00d2087434880d70132026c4fe85e914a908760f387b9068a230408e8a590ba2294c034867f0322079441e83b303ae0eb4359821d143e0b3c0fa8251135e0bfc2f18ae30b5e09744fe411d8cfe079c3dc81e5107a07844aa80d30b6e0ecc0eb811d09eb138448b43458322079c3dc81e5107a0eb42d885cf0ba60ee452c8a5304fa11840348553068a1acc0cf80fd14ae13d407d8a1e89eb16c42db84bb03ce1ee40f2883d07660eb416782cd03ea26bc32a894301ee009c609891717be042c349434583ce1ee4230827d182d06460698393072a0d240c88345031a0d344f58a1f14ba173c52c8a5b03ce1ee423081e5107a16dc36584f509f6295c30b891694b727ac50f81e70f72079441e83b3076e0094013901d135d28be331845b13f518fe0f181e70ed6236c069827504fa229c2e789148833116c03485b90c7e1062435c0d310d61fb45d5860103c2078c2418045145e184c30a88d701fe22e2517c1e103c621bc1bc857111c2151c517865a90d72eac30080d303c2078c0af8161090601142b7836d10d622041a1865d145f1cac4bec7390ce121ae0f081e503c61f8c309861510ee21ac07fc0ff16a524560f081e3122a056c4be44838b520e94241491781a6245c52d4943876616dc1d682cd0e5e1cfa460c0d303c2078c460491783c2078c48b48c581a607840f18a2f128605744624b7b83c20794000800502692b7602d840c957316dc2d484dc81a730940f081e303022dec6008bab1726079c1db83a503ca2e3c6148b83175a000c003805f160e099c12f80d3171e2dec1d981e7076e2ae4117821915ba1e0a614cc29153210341e180070006079c0f283dd07da013455c4c2989462cca612c1e103c606045c34c21889a103a60ec3b7074a099a60dc27d0bed305e11885f6982707844aa809b013229542f789fc8cdf09f4230866e981f016c214840c980307840f1818117352b7602d805f15ba03245834a458d5a17ec600495b8afa2912065c95b08c209f41d3839d031e064c06686ab019606c40a2495b84fa256a08ec27d09f60c0c1a6811d12b706ec0dc81b5073a0334355895a823b0d342aa846104fa13ec18183a70b3e06dc0d985fb0196062c08e44f98d56033427c8c04981b16dc1d98518980b00a422f8c018292062c06d4bfd804a0ff25fcc5f90cb2135a4bfc1e703c21dd413e895691bf07840f1895902ba237a470c1e103c62382400c1e703c21dd4230845912ae17944a847ed83c2078c0f287ed02ba20024adc0cb0316051248bc91702b625fa405c1e103c60794405815b0fed2386470895a97bf0aac154838717b70c141784705899a1c12512ca2508f91afe2ae902a8d731afc35c4bd98aba29c2191c0f306460aa25e9c24103dd2f3e0ed81df00dd2f2e1878bc78a12055a5e1c1db03b208dc0b1408981122bea30bc3110c2e13825dfc28901d52ed625984b5073d2eb6211840c88d309c423484750be52eae3328652974f0ee41aa82bf0d992a4e12880c3086a176454985da974b04240af829a96130014001903e88d715642d3846b16112e861618620973b00240be4433802e10ca2c5c37b0402162c0ff4a8788c6246c2468a8709152e6625483ce972b126c23e4b89801e3f425bcc89f0b02103259bc0f320812b7e002808c95770b0c0ff4ab189362d220ccc19916012aae268847e9353137409b4999804202f2422c4cd099e2dc2414c1e703c22e923e1c5b703ce16ec0f2804b00a6004c1fa40b38b6e079c2dd81e507ea02cc02947af87ca2ae23d4c3e5007d1a1655a821316ad06662db85a90b7616c44d4849b163d02ce1d983b7045100fe0f381e103c607940018001000a2b7c05987630e9a1ddc0cc80fd0f7e1a1401f817f0f8605745c88b828d0b079c0f0877703ca1d340f18763026a1f040878b9116c106661d987a9075a0e941db8015166e003c5588adf16821a141098b3a81671ea400787af156202cc01383ad076600541db83a5166e2b7c0cc8b408d0b0eb41d983b7074a2cdc0ccc1e703c60f042088aab03dd02ce56f87af03c607943f781990a9e02ca0ccc3c3168102ce3d487af15be2d040cc815903ca078440181e30fde05740ad883b0166211400a88291332192455d88490e6a02c4342499983ca078c3f781e1100606640ac815b10760eb41d2833690530ecc1d685b103ca180424c82cf168e20a4297860907722122059c1e5108a078c3f785a90b6214f432488490d0a0d34059419983c61ebc002800303c22ccc0bf81990a622d0a0ccc003000a078c0f087af166605f40bf81e50fde2b7c5a085b70b5216c45a384b91082153c24c819901621cd455d89990a6d2aee3248849069a)))) (q (q (ReplayFast.packedGroup 6 0x198447041bb8156034c065815d03c6079c3b080b10fda0c0c34081e108b6116446988d50ba222742f28275008a0de406b41b381a602ac05887ed060613ec340815d03c6079c3b081d70fda15c410e81bb08b6234c2e688e10ba222a4013827901ae19840d9873100f2051a10ec1e30a8e151447085cd11a506ee013827901ff03fc0dcc59f0bf6036206bc1e703c61d840eb859b08b6234c2e885cd1152238417d87370cc1032e0f081e70eea034c0f180cb12fe09d4137892d126a17444a7845b0bce035a065c0ab03c2078c437854903ce1dd405880d30fda0c0c34081d70196011406b845b08c211644a7895712a217442e685e9125a238449a83490cc20ddc4c340d781a602ac0f081e3008a15bc437854901621fb427d868103ae0eb42d8870d0e6a055406b88e0828b00a422f811d948a167a065c0ab03c2078c43785490162034c3f6830309f61a0408e81e103c621bc0f387750b6e075c2dd88010b3e17ec3568a45180a032a08fc1d70cdd04760f080d301561fb405885990ada25442f2895703c2078c43781e70eea0c0c27d85b70b76306c38e871f09f22914065cbfd129902c605880d30156057c0ae81e1181a2562058c0ab01a602c40f081e311be058443f40b1815616dc1d9886b09c102ae2db83b30156146448b40ab816202ac0f180cb072e078443d81e50fee0ecc1d284fb023a05140a3411d816202ac31f88c103c6079c3b58275114e034c46d827d122a174447c8551072a266c35240ff836206e439381468197078c0f3876b04f206ea055c1e103c602c443d81e50fee079c3b588db01a60ecc1db811f019606c404c809b116a23fc2f880ab07260cfc19e88a7117a047448b84fb01fe051c0128027203a225207fc1e30162032c0f0887b03ce1dac04c88b5013623fc2f888db01a601140dc836b12fa1a8a055c1e103c6034c05880cb10f6079c3b58099116a026c47f85f1008a19f40d888db06d607943fb81d701fe09dc27d8303015503fe0f180b103c221ec0f3876b0196026445a80d30372047c46d836b03ca1fdc0eb8027112a03fc48b868106060e4439c86710bda0112065c1e503c602c43fb81e70ed6032c01381bb912a064e012819187660edc11740ff83ca078c05887f70b6e297c5d586150c2622f407f8904819709dc0f181e701621dac06581e110f607943fb83b3074a1a4c0a2c10b021a0bc4466411f8196078c05880d303c2079c3b588c1023e15442a68a3f120a051432881910376064c06c41bb83ca078c3fb81e70ed600a447683c1036f0f1c5f7419383c602c446d88c1068619fc0f0887b06d607943fb85b70766075c34c80cd04420e7432e83030c0213d20c8c0b103c6078443d81e70ed6026c47f8099116a034c0a280450196236c2f4895b0e7a24520a2c1e303c202c443d81e70ed6064447f8145013217c445a41458162078c460811f0a9a24140f080d30aa228fc46d83430cfe032c43d836b03ca1fdc0f3876b03ae05120c8c1e30162230408f854d120a07840698551147e236c1a1867f019621ec1b581e50fee079c3b581d7013605166068917060616bc34880d9004a00a42cb88ec823f23040f180b111b60d0c33f81e110f60dac0f287f703ae198439b81bb05f5032e0f180b111b6079c3b580d308c2116448a85e111fd02c606980b1023e051418e80ca828b079c0f080d30162056c3bf81e30d0619fc48a89810b9a173c4b6809100d22a9208fc1e703c2034c058815b0efe09f448a826f0bc624f2065c0d30162202c35880d30162202c0dd80ca823b0eb42d8861501af19541dc40cb83ce078406980b102b61dfc1a0880b0b6e075c0f185bb0b5e0bec4ff839d0cbe08c439b8b850d5613e44b280cb01ae0e9c2a9818f0a9e28fc0a4814512e5035e06980b1068216542fb891501ae198446040d783ce078406980b102b61dfc40581e30b9e1734496896d00ce047c5c8841a8197079c0f080d30162056c3bf834103c6116c2308a3f122a173452688c08163034c0f381e103ae078c0f28955107a1ee40c8821d181a245c34084fb023a2eac241804506f2032c52c80b10bc22952058c1d701a607844aa81e70f72079441e8c0d122e1a0427d821d0322078c08e8bab090601141bc80cb14b215f405884590136035c13a89eb0b9e23042aa870d0e6a198a06bc5af074e1a440c980d6823b079441e8c0d122e13ec340821d0322079c3dc81e112aa034c0eb811d14b209f423080cb036e06cc1ba83710d2627f44628025004e2d6c4d7411d83c2255406981e3023a0de41ba80450bce27f208ecc0d122e1a0410e80b10322079c3dc81d703c6091417d811d0e6e27ac0338af901221734460825d8aaa198a122c1e5107a303448b84fb0d0202c40c881e70f7207844aa80d303ae078c13a826f13d627f41a285d10bce230452980450aaa198c22d857d13f508760f2883d03770c0c13b40b183ca20f42db860101620be418188c50e5e245a058c3ad0b62180412e8a5d0772079c3dc821d13d6019c13a819103ca20f40f0895501a616dc1d981d70162063c07e80fb14ae287c25d82cf128607a448b8655048a1a0427d86c713fe17b42ef81bb06ea19bc50740b183ca20f405886b189f609de60689168163079c3dc821d13d6019c13a81e5107a034c2db81e103c616ec13b8a4f0162166c2a9854f0d96) (q (ReplayFast.packedGroup 6 0x1c866ee80ed1bd91c7e67d80f119d9163e2c781d08bbb10ec2ee46f78dee344c07b8d168def03d40798d3a8ddb08545e946d3848240d20d3c2b91fd105b60b681a682bf057c1eb46cb8936126467f46ad8d5a1cda364c2b319fd1b1624e8b34843f087c362871e8d8f12747f446b389322afa1b6c36d17291ac615b85468b93002c2e4840e8d3303bc73f46938a6a103a338c2b303e119be1f183d712321ca230ac52f0c2918c631885ca8cc708540f846619d9e0c7c7b6465f88761172045c0dd0115197606380a48ca3042c570463f801612f231ccea901da397a311c3e3191d185e0bb80c48c2b103c309c43b13d1041e15b81068bf72e9423e45f187ca2a822f6c3e5145917a624e847c828b0514027415382a6012a2e4c009001617222f3c3e5198d172606e85c90b0a02f22e4c009001617222f2c3eb04362b022e4c0dd1fbe02f41c4c38903a1057e21d815f078116fe24d8abe8b5f133c1ec4153829e054c286804e8b3f13f425c45678116023c2b3902a8b3710dc1cf409381161b4c049459983c6079c045459789fa130218ec1d906390ed61da809281c710bc071808e8b2b0dec19d456f94e2023a2b6c543034515261ee83c28a8f0c7c14d45458b42168c26045438b5a16cc26045418b0a073a129c25304960cea29fc0f7054d13e618c86cc86db144c1b644f58aae157c20644bf842a260a25ec3db08761bac207448387ca0f0a20dc00f023510661f187ac878f14bc53c839d950e103a1cbc7dd054d0e5610a8a05142d0e4e15a8a32872312fc2d584bc86e30c7c7f0436d953210321b5c53b00890d7621d89f4868f168c29d43459532102a1a1c52f181d0cfe289841108190c7633e8a4085ef077c33741a380b2068a165c33d05ed09f6582840a823f118c08f4277860e2d7a13ac42316f104a60078128816b19fc05a422d88c2306a115c22d076208aa122c05b165d05562aa815481130d74044421d8a0e185a0ddc38d16a106de280872e836711d4443419381ee12220afc411081505161898152823f11941e6411d8962122400283ce81ff03bc15340d78a82168429f40d389aa0f62065c27f04cd02c600a825103f902ae20e83cd08ca102a022c1e103c6034c07f80450156032c0b0815f016215b42f588748163034c065831d03c2078c06980b10156032c0af81e502c21f8c27d81e70eb21a0408e871f023e24b419f827501ae166c2a38545110221cc2e685f710f9035e39b81e103ae078c2cf866101ae220208fc1e303ce07843ac81d7023e167c22d846110e6174443e411f83c2078c0a2411d8162034c05580cb02be07840f281e302c21f8c18181e70eb21a040eb811f125a04740a2c5470a8a22042e98872823b034c0f181e10156032c0b081d701621a040af81e70eb207943f18303023e24b427d811d1102173c337887c823f0cfc13a82fa823b02c406980ab0196057c0f081e503c605843f1830309f6079c3ac868103ae0d0c33082fb0e6a09f413a870d10fa24b422d85d110e503fe05880d30156032c0af81e103ca078c0b087e3060613ec0f387590d02075c2b7836d01fe22042a383430cc21cd439b870d05f6116c230827510e621f42e8892c81ff032c1b680ab0ade02c4069815f03c207940f181610fc60c0c0f387590d02075c07f854510e617342e9887d125a09f419f87a081ff034c05580cb02be058406b836d0ade02c40f081e503c61f8c27d868103ae1a7a06bc1e303ce07843ac845b08c221cc2e6887c819702c434080ab01a6079c0f081d703c61fb427d8303019618045d580d702ba15243ba8483008a15bc07f802908be051408e870d072a09d439a8663125a173c47040ff815607840f180d301962eac06b815d090601142b781e70eea152405887ed09f61a040eb84190156034c06b815d03c225340f180cb1756120c022856f0a92180405887ed0b6e16ec4a780ff023e0efc1fa411d83c2079c3ba81d712ae25fc230811c823f078406980cb175602ac06b815d0a92180405887ed060613ec08f81b712a5047e07e8149094e1bdc35240ff83c2253c4a681e70eea13ec2db85bb004a009c1e080ff07fe1c841e386f712a603f425340ff860613ec34081d70c7219bc2e440d783c6079c3b080d301561fb406b80270326222a06bc1e103c6034c0658bab09060114055886f0ae2079c3b0860101621fb418184fb0d02075c08f81b311ba035c1ca8275113a17442e788d3145e238206bc1e303ae1fb40f3876103c221bc2b881b311ba0de406b80fe836709f423080fe823f078c0658bab015615142a188d31806108c1e28bee8197078c05580d3019605743f6811f0a8a150c46b81bb01a602ac08f80cb02ba078c2a288d30a86235c0f3876103662374230827d01621fb418184fb043a06c40a38c170d5106ee0f181bb11a508760f381e30ec2118413e85b70b620364066871d068e16fc26083c711a106ee0f381e30ec216dc2dd802500522cf4468411f83ce078c05580d3019605743b081b311ba15c405887ed09f61a0408f41b383c602ac06980cb02ba15c405887ed09f61a040eb821d0366222c0dd859f0c461c342fd865f0e6a0b2c44e8277048a234a165c21d03c60ecc1d685cf11c20b2c5f588b884ef079c0f187610b6e16ec13a806b01b6106c0128029077e0ffc4684245843a078c2e885cd1152) (ReplayFast.packedGroup 6 0x16dc2dd83f498370fd40264b3b816610441db83ad04aa2cec1e284a30e52306259dc0110766079c1d683b7074a079459d83c107ba0134029801d041a2c0460bc25f040d02ce12880b2981b01142db85a903c20eb42dd83a51819304e1f183e515913036199833701e6068a174c93705d21e7c04f877685d3079c0f082e88167104421480b29817144c18c8044980f16dc2d481e1075a16ec1d2804503460cc2059c3bf01663002602c3310089300656283c107da2fd25fec287045d275600e89d497d7157c25d4a4f81ee0dfc5274be580322a94551820097bf05ac53884fd0b0e13925edc05f0189298628c8a610a0e12225d2c5610c992e4e281850909112e461fa83fd00260f425c7c1f50c412e1627e8561073d073e1c28139039d295652a8b7983a2074c5afc02102712d6e30d82cc85db0a7c1764641803e04ca2b2c463087215942eb451b8b72190428d4b5180b6003259ec6650c392cbe2378438960b0a2412a4a4588ea29122c5c2c30b152be61ac8af6895f12bc2454595860a1652548c5ff15212b863328bab0c9e160c2ab85388b8b133416c85c50f592b0607b848d0b2e29c2552c01903fd29c607b848a94bf0b0c0fd4a5d979604da52dc73f17b61b321a3c557068e12ea413c8271e763cfc24e8e06904f296c4138e0a94b7128c24d8f5094b310ec44f4a5785ca0c3c0994a5581e603bc0e84a5381e605f4527c3850555163e05d858f017d06ae2b481aa949b158c81543ab875640aa522c29101cd2906004800105860a9c2c5c58b055128fe004848900022602517c50b096d287e310861b0a160c4428c435f8bb217541af8561077127f62588488873b0e7420649eb87d60f5a4c0c981079d18ee31d850f027204d41c282ea8337066c2108125081d26061e8819b091525461068905855607f418c900e816f02dc0c34345889a0d12042c08515f50bde34182f681c7003c071446b88d61a5a43dc06110f51a4e030869291bf0c640c348c1918208e4443486f90de046459a849b1c191c26384820086a30d4419847ed8cca1932158c43b0811046616b84cf08fe0464460416189361264718415f8fda126c0af82b102c22afc3a047ed82c20ac40af87ec8bf713340df894e82bf25440af42b18bf60ac40b089050936237a482c5fb056205844c388dc876b001400583b48bf725441588161120a23b2158c9fd1302126c1588abf1e8d0ac618f89fd13d6260424d80050bf60ab415782b1172a11ec100829d12e6145c28a84c5047a0b541e1823b07c60f7c12c8bf7074d283e2ea85df0c99281655f8f5693d727f44f58eed13ff1cb478b49fd92a226024f5c9810566126c2fd49af827e04da4c0c98102be38224c0c72d1c66057e4828e3f07c6002c0af46518cae1942482c4cd0c7d238624c833e8ca308f42ed4161930219440b0886f120919464c088e113d638cc16d8b35091e12644d78e3082c32cd44f589fd0ca2126424d80051bf238cc7048e3105be2e3455d411982c204624fecb35093627ac7048e2f097e38ca4f5c4cf0c7d26be332899b8e1218824bec9f5085219942f085d491f319942ed48e191c225f447c89511d2203b476c497d92fa260624d8b3492fb133c31f8e3492e7076c4b948db855a0a5c46d497383ba04124b2c2b3053123864b989651302238424d897d1eed26064c0849b12a23ee44c3c4cd08f52606709897f8e5a391a32fc65f13e925f6005833e92e72594328496d8b4a14ea3d7c3dd03ca079c02687ae92cb25944b6886f1c8125b64b2829511c12596077895109362cd4748436d89360db24acc6650ba90ed6607842904a20ed40614957851a03a24aac2c30185245e3328916926b1874575893492a7128c30749178c42187427a891691f323e46f249518936002c1b6494f881e25362898b9492871994310493d85b213ba49ac5070a3124b629c80448c63001400582510162011c047461f855a18c430f491989463ea21b5c3a50b620eb419a836a922f141c25c491585ae0b6c7a949059bde03cc70d48ff9c7203c46f148f981da37ca0b4c1b102d123b670f80ef1bc51a7e33e869e8e833a2c0768ed280ef19cc0e080770e8123866f280ef1c41237e70b80ef1bb5237674780ef1ee9236e523820891af0b1c10048d58c42186c469c31114c1221e16b820a8eeb221c07b8774919b39cc07b8e88918b0c6414e48c185ae0a7245ec8bd01ea03dc6bf48bd9b0603cc6d248b984be01520d2c353034922d61f683c08b3710bc2cd48a989463fa2453c535181d227612f8a16912b0624084487b8a6a103219fc3c5067e11f234cc87b01ee1a62445c3eb0282086401a476b8ed603c407b8e5690f739c40788f648e7b1cf407b887a910f39dc0788f78910339cc0788f6e8ca30564328487f9cfa03bc7b147278e4e03d407880f71c9521ee39e80f11bad21be1f185ae90d721ac07a80f71d8121ae7b780f31da120f641e80f501e2392241ecea701da3972405cea901ea3c6a378c2b7053516d672c80ed1d4515062da86f1088106ee2a08be503761952400ce2d01e2376a3fbc1f3046e0a6a390c7f70e4203c46e947f782b203d439047ed9bd603b46ed47b9980e302c2fc477f841a29da3bacf7901de3a4a3b5cefd01de39723b0c4a307891cf66ee80ef1c311cbe12081f28e4f1c9c07680ef1d851c9e72780f31ce9))) (q (q (ReplayFast.packedGroup 6 0x3bc4d483b7074a099c03d81e703c608cc5888ae306021004203800d023604c455e80c90f371da43cd806d0f950c0607781e703c20c04202800d023604c455e89e501920eec3e7423383ca16dc2d481e1010e03bc4d482330f27137409a430183ce07840f1879306021edc4f1806711591ede04c809d12d108ce1db83a5010e099c00f813103ce13bc5698aaf13ca23643cd823304821edc4fc8b0c91b3079446c899f104523660f182330482019c58689f911b127960f381e311661e9c03389e480f7021c2d481e103c616c403d85390a6e2cdc823805d05a2258e5dd84ef163501ee04380ef03c207945dd807b004204d409984c309020b447ed800312c62b141ec83dd07ca0f3c5f1407b83c2021c5dd80ef03ca2c6c03d81330ebf0b44277407b810e03bc03183b7074a099c5dd8b1b04be01ec24081e703c607940038001003e16645628ae9168603243a5875f01fa1e9203dcb1b03c2079409a801f00f53f6e0f381e11332048a6f6caaf07b21b041ee83cf162d344e12f8204810f032c04380ed17aa2c56298853506d51ea62db85bb0f5102ce0f381e30b3202cc04640878196344c5eb80870a2607840f2847f098604dc43882d1162a13bc5d9489b983a026444d4d1381962f542978bdc8f530fdc3d44a95875a0e9429780450662292454a4ced80ba2a524f6c2d90da9032e1d9829503c20e940f280cb098637b2065c5bb0b6e032c1fa8fdb11ca05ec1ec48e583ce0794689487183ce07843ddc02100be21c23cac1e703c61e5447287bb00ce27b2602c063012129261d683a51491032e14a80cb07ba0ecc1d282eb03c2079409b84c307b1032e67680f1052a0ecc0f083a503ca301400380ca9fbb000c1e74fd188460f32602cfd11fb633b414a83b303c20e940f282eb026e301424083ce980b0eb41d28c049fb733b40788295076607841d281e50002032a7ecc3c909153f46676829515293f3e1f58bc49f9b0c6414d4ed983ce07840f2801f0022190402582d117193b0e1d981e3076e079410982270275392610981f0918b11fc28988c5008937b6175813699db16dc2d481e103ca26a414a83b3074a0baa51ac51308f90dae1b581e103c60eb41d28ced066622fe030817c86d716a41b5482d917e03f4416496383ce07945c6804a90eb2fec5a1876117c51e4e0f381e110ea258c51a806d0ee6027c3c94a3583ce07840f1875f013e1d624b1c1e103c601ac04d806910d121d63cb806910e91e5e0f381e30f2e01b43b2407b80f62b124a9c1e103ca1ffc41888030226210a3ffc7ff146a043c4a247ff822204344b1477f80ba05fa1ffc4cf09aa30421cbcac502822d0a03dcbf50b6e16a42dd83eb08a20ff4174406380c601ec5dd406380c61ffc0058007076607841d281e501970bac099407b96c61ffc00183ff00c62f5403d82ad146501ee3bf81fe80c72eec1ff87ff00c6002c0018b4317e201ec5fd8397157501ee3828bfe80c70ffc3ff800b000e000c11e85b703ce16ec0f2806300f6032c5dd8b1b16862e1c5fa8bff00ae2ba40c5807508220e5c0ff804b15760ab41fe8bfb1382254c5f14397841a07d41cb48138c66204a0bdcc1317d20fac561407b80c61ffc0038003183640e46df40638ffe025c03d80631806032e1978533008901ee0f087ff000e0794005809702f604d42d485bb08a20e9406583ff000616dc0f3807b1bda0114154848103ea1a5c02583f705d2304c5f14ded8ffe0ffc04b800703ca0784005817b02660b44001829f03fe08341048bba82f716a41d283ff0ffe002c2db84e514b612340bd825100c5379608783da9ba71bac0224b9d83ce078405d85ef0179266612b820a8fff1ffc0f381e113322e7412b80c108762d8c01d8bfe973b1ffc4cc823d03ce07840f1823b0632374c2f78b9d0175374e11d831903ce07840f180bd173b2e746f2499983ce078409185ef133122be076817e8fff0ffc11e83a501962eec58d8dd31bda097c0f381e103ca13bc10382d1041a04dc3ff84c3115e2b126f6cbbb04be37965c385a90b620e9411d8319063e01145ea8a5b0a71374e58d8bbb04be08f40f081e304760c64601817d166e03b45ea88c116c522be1ec802d00561d2a3ffc1e703c20794008805300960f7400f83d916c6044408987fe90eb07840f188af013221d26bfc3dd07ad344e00f804c964703c45914c1b8b520eb42d883a5183533b62d483ad0b620e9419985370089021e2d483ad0b620e940434a9583c2078c1d683a501ea24c454a4c1b866e14f4022460d87660eb41db83a516e226443068b6c964716a41d685b1074a03bc076808687ff0eb41db8255125a0ffc4af8b230b6e16ec1fe4b2383ce078c00b808d000e0ecc1db81e50452012a56fc1e703c6002c56f43ff97c624b41db83ad04aa08f42db81e703c616ec0f28ced011a001c02b8c1b183a16dc2d485bb07fe304c22882e9161a2abc35a8b2299db0edc1d68255001e2f8c0328c8f8b6e16ec1ff8c13007d24b638c83ad076e095421a8be2810f0cc4496407b810e01ea357c1e703ca0f041ee86af00a526660f381e113312e7e10d8219173d2b264f48ac8986f17ac3264c29845e07fa5c7c02d0ea52cee20883c08e33104438c83c085d3079c0f082e88e33304c1df80b3075a0edc2e9825508222cec38c81e703ca30945c78052984b) (ReplayFast.packedGroup 6 0x2ad209dc015016503ee01f81e703c6081458180fb15b2035400b8057036e0234496859881f700fc1028b0301f61e545b28b31027601143668513090a06445aa815b1ff906460f081e3032104ee01f8b3106060ee409d4303807e0c0c59880fb091e138227dc03f008a14bc5ba437981ea14c41744303807e0814581879516ca2cc41d683a5056e0ae45ae8b570d9a0ee400c8201066e018c297842314c5081601f879516ca2cc418182b705722d745ab86cd0a7e2a9400c8201036e0c64168820d047a2b641dc8b55031600fc0b1806f013208145ac430381f6123c01f8b3106062d741bc8ad9077213867f48b54877300fc34a8b74860703ec247803f0f2a2d9459881e703c60ee41818ad8877300fc7f48b5505360c64022853316e90de601f81e703c60c0e06a8b62836f005c0f181e701aa018c10040fb807e2cc43ca8b6501f606dc5ae82b70c0216dc1d984e106f2195c30641b78c02078c366853f032629c40db830306f2181c080860912410de60f181e5105e180c4164303875a16c432483b882b700fc5ae8ced063e2d5209dc03f102103ee01f879516ca1eec58180fb02762d747e681e11282078c45d803f143a056c5aa80f5032301740be413b807e2cc40f180fb03ca20ac0f089410f761e9c3ca8b650c021b3429f819314e216240db8a27144615f41bc830309f6070435d8079028e00940138191027503ee01f879516ca2cc430081e30b62079415b82b916ba2d5c366853f032629c40db884510e203ec42b860510b121c64848605121521163248ba68f771eec3db481186321bc45ae47bb807e1e545b28b3103ce07840f180d515b21eec0c58b5501ea1f3e298806102fd1eee01f8b310f4e1e545b281e103c621dc45d809b056e0f6c5ae84c303251e5601f8b310c0216dc0f081e30b6211dc24e84bb0f2a1e9c3db847d0a261eec43b88bb01360ae41eb8b570f970f742d347bb807e078c0f380d515b2062c0338b55206a01845ab840f0b4e10ec6bf47b7807e2d8a3d5c06320351e9e0f381e303ca1eac3b380fb0ea51e562d886010b6e11dc25d803f166212743ca83b7074a0ecc01f83ad13222ad42db81e30b7607941fe83eb11d2288407d88408f2b00fc581879500be2d8a3cac01d0f86083401f81e703c202ec12b820716b11dfe079903687ef035403143c9863e08ea1d3c03f17062c5c0b48b608603079c0f28053007e0ecc1d683b7074a2ad45ac899115b22c0c180821901921e1a180c03f07660eb41db83a5156a26441f68b60831f00fc5b88b5905b22d720c6c03f108a0ffc5b2417b807e2d5426a8b968197063c0c683a6810f07f411e806e80f7123c0c9404b83ce078c007808c807f032c03d80871646012c01f8c0715c900fe0438b2303c2079401f800702660b440bd805712c505ee025808715d100fe025808700c600fc2cc8ae8807f0c04043804b15d216dc2dd801707ee05ec01f4301810e012c08d800f15d10ba60f081e30efd08ce120823a8097012c0438ba304822eec5088bf48097021c0318b2300f601140f381e103ca08cc00f86410022012c4fc83008467021c11980630b6e16a42dd85b1076e0e941e483f70f4e0004010859904ce114421c817b0f2a0ba456947a7846616dc0f081e3010e2c8c03d83c902fe0eb402283a50662018c2d483b30b620edc0f2813509ba29c4260822f14bd0f260438063164601ec02281e103ca000c00383c913f204ca1e4c08701962f52119c08700c6006410081fd164601ec02281e103ca08cc099829f0603032c1d983b717663b64117423387660edc7fb408780f60ecc1db8871010e03bc11980070002007c206822f06022aec5d685b70b760ff41d983b7045e10440f081e302fe0e94133817b07921e9c3db8bb704322b0a3dbc71903f91e9e5f48b490ec23062180c5b7046616ec00f8871010e001c03d83a503c2078c077817f081e0ff41d983b7045e10ec1338bad02f61e9c1e48301173e2f121e4c1e103c6249444689b90792057458347a795922b0a1e4c1e703c2263449280990f0d08ce04380ef00f601140f081e502660a7c119800300b60f243d387b7076e0eb412a84090bc217623c1c98d0f0600a440847b787660edc61447a780f608cc1e484090876000c6bf88e48f273f3c55e475f932a272404f8928879308cc03d8045074a0eb40308337010e07840f280ef02660a7c0f081e5026a16dc1d98519167a108c2db85a90b62130424584dc846701ec022808703c207940778133053e04d41d285b70b52078c1d6817f001a0cdc20684dd046629c2180c21316f908ce1e485b7076616c426085191679021e03d804503c2078c1d683a506622924457407b83ce078403d87bb010e01ec119852f01de2f4429883a5075a14bc19b82ab05a213bc596423384660c045e084cd17990c060f281e10466130c09b82d106021d7c2668b288ebf07940f084c30ebe04da180c4ef163d08ce2db85a9046613745bd42338b6e16a40f081e504660b444d44233876e0e94043826700f603bc2db85a903ce07840f185bb03ca26a4119805b01aa0234006811b016610040988bb7162e2b0c1fb880904be0ba401487a68467144c1198301080f11fc58f430180f6021c07785b70b5207840f281bf0f2608f4003801f0816227c208871915ce01cc561423383ca16dc2d481e1010e)) (q (ReplayFast.packedGroup 6 0x2fec4d284a317e211ec5ca8577098e146a19ac379066912160f181e5090a1fc2270c0a900c623e443a448583ce079441080670e9d0fde03a8b431636062c1dcc1b102c6302c0c8437983ce07840f1837910e6019c3bc437983ce07840f1806d00d61d620dbc0a900c623e4031836b0b6e16c426081e703c62d0c5fd88750316128c0db876686d7079c0f1806301222ba219ac1e703c2078c497886900d21dca199c25f176d0c0e03a803b17d902a60548c028603079c0f187c713de019c47a422783c607943f38069104102a60548205044e01d4596830108161024030851302d22e6a180c075087601545cd81f508ba3052113c205165a097c5e8417d887627a457940a982fa02a20c8c1b102c905f618c817d007e0e9452d417d808a16a40f081e30b6214ec29b80f3117d04ee2d481e103c616c4022869b02f903ee267847e815302a41b58bef02be3052054c0fb0152138460140a9983602a45f781e703c62bfc02d815b011a1ea456840a9875a0e941998bdd0152011207dcadf15fe0eb41d2833317ba011407a80a98152144c5cd8ffd16a502a618f8b9a80eb00fc03a841101f6002c0548b6102be2d8c5b28a7916e902a607d800500ea104401f80a916da16a41d685b1074a1c5c0c880f306f203ec002807508220f340058301007e01d420880a902762db20c8c03f01522db403a841101f6001438b8b6507a2123c1d683a501f211f42898045066621ec09dc06311f103ee01f8b63007e02a45b683b3074a064407d82c305e20a9a07dc335007e03ec56c83ad076e2d5c1dc813b04aa09041fb413b807e01d4208887b16aa064409d80fb044e2cc42478ad914c6144c7fe868906050fde0f381e30eba0784434803f11362c0a1dcc03f16e90de629d833700890cd601f80fb16622b6403a841103162d5443d8b74844f00fc56c80750822079c1d683b703ca1a5c1e880131662089c034806d04aa1d2407e8798844f00fc5ab8ad90766078c1d683b704aa2d6411382410d0a2212180c3dd00ea104420582e988760f5a0c8c13b007e01d420880a916da0eb41d28191096207d4525833509f5064601f813b16ca01d42088191091e11f42898045149210320c8c03f16ba01d420883b3075a1a5c1e88b5700262cc41648ab505663b0c5ac418f88fa0f5c2478706827704ec02f80fb007e2c0c2db85bb16b2097c10383f5041a0c0209dc07508220ee421d803f16c20ecc1d683b7074a27a44c84075807e04ec56c819116060ba45b0837900e62ad4357803f02762b640c88b0305d22d841bc8073156a2d8c5ab80111662063c03a871903162d5403081f5081a25345b24379807e0644581837916ae00fc0548b6d16e208f45ac825f127a081c5ae820d14bd0de601f813b04822b62174c03f02762b641748241007e04ec56c837916aa3f4c5984379807e2d8c030837903eb03d40fa4379807e2d8c5b2818d09790ba601f8b5700320ba411e818f807e02a45b6820105862d740c7870885d300fc5ab8b71003204ec56c807505d22d940c686e50f590ba601f80a916da04ec56c8b6309620bcc2988a9a832300fc5b1805f01522db40f381e116b211340608829017a095c0008207041608343428abb031d056e0078191009504ee01f8b6301f7078c0f380d500b601940ad82e8815300fc09d8ad90c0203ec05482e900b62d8a054c3b3075a02a2174c03f03ce078c059859907ee2d8209dc03f02762c0c07d82ad0c020ecc1d682cd16621edc242830301e60ba41bc851308fa2d92242c03f0b6e16a4247849d16ca13940c943b9807e102c5b1413b827603ec300803f07660eb41678b31090a123c24e84a316ca2d841dc869716aa10440c58070890b180407d84850276025c15685b703ce07842d883b7074a0c0c1dc84bb0ef6027c13387a4877318041d680fb07660b3407b803f0771121607d82ad027612142478601075a0ecc16685b10b6e12ec01f8b5901ee025c2d481e70b760edc1d2830303ea099c228825f0f4513860f081e300c22c540bf448581f618041d983ad059e00fc2428b31047a04ec01f84e116aa15260c5806e89c318041d680fb07660b3401f81e103c603cc03181f500c22d940bf849d1469121609d809701f6180401f83b303ce078c1d684e1090a1d9c1668b31093a128c5b28b6114e2067434b4485807e04ec0f381e50a921d2424287988a9316ec04b85a908a200fc09d80fb0c020ecc0f381e103c60eb403682cd1662062c5aa80f303ea01845b2817f093a06743e444e1827600fc0f381e303ca1d943a887cd090b03f4598413b807e03ec15686010b6e0ecc1d685b1059a04ec24784bb01ee0c0c1dcc1f516c50c0e01f84e1166107d60f081e30f9d04ee09d803f16c60ecc1d6860101f60b3c2118696827700fc0648ab51662078c5b084a302760f1403481b780d6228a09dc03f1662128c30083b301f60eb416781e703ca07d42a4805281f7180401f85b703c2078c2d883b7074a03ec0db830316060ee409d8ad90982121403488770132099c4584485807e16dc2d88b3109821e9a09dc0fb07721edc208803f16c2079c0f1805b01222cc409d823d206a2d5a1dcc1b7007e03ec1e28b60860700fc07d8b6106061d845984303807e10445b1820580be2d2a0dbc03f01f62d842518b3083231c642cc415b807e2b645b0800f0f52) (ReplayFast.packedGroup 6 0xec51f41e580760e720f1c03b0b29078601d8be4833700ec0cd41d78076166a0dcc03b078d06de01d8252836b00ec5da41998076091a0c6c03b049905f601d846a82f700ec543414380762a8a09dc03b04f900e601d8038824f00ec33d412580760c9a080c03b0249035601d85bc815300ec1de408380760e7a03ac03b067501b63818a2b0df501ae02f8c2080d3020c5df406384920a3c0fe404b80be09d2022c00f024d00fe1848156807700ec02581e303ce035401d804500ba01842d485bb08a2018c003800300ea00fc2db81e703ca2ffc27284d501a6050c1ee804d072d01160228069007607840f1806d063201ac59b8bd5007e16a42db847709be01d426781e103c6079459a88c5053621b40808b4280db01d402284cf1ba50116034803b00da0c64022813b0a662fc2036c075007607840f1806b12622cdc5eb891f182101ae6018069815200ec0be806900d607d458d406b80ea2c7c2678b1b02f6144c203406980d200ec03581f515d101ae0348aed15d201d426786eb02f501a60be803b009600fc2db85a903ce07840f183ad076e066403081f509be01ac12a889f087601b40c6896b10f201a43be406d809627041ee81e703ca01b40c6875503c607943fa8069109501b603a810f07a901ae03a833500da026c6f2806a833300fc2db85a90b76018c22883350332026c272806d80ea0cd4036810f03ce078c3cd406d83ce0794242806d036905ee01d806110f605ea0bec20502fa0074574806303ce07940db839700e901ae242806b044d06660f183010f2e01ac03488a082fb00ec02e8b9c82f700ec0f081e3075a0e940cc818081ab035400b87aa8287079c0f181e50fea1d54411880900ce2b4a01dc03b0286306a0adc86d1195050e01d8c2700ea012c26a83db07b210ec1ee80cf8846227c00183cc8077033c0bd8075009600ec2db803f0b5213940ad8b8b02fa0f7459a84bd091e3f72067c5b7007e16a4272803b019e056c02f807500960ffc0a1415b956603dc54a414394b20f6a067c04b03c6079c01d80d5019e16dc01f85a909ca01d40a181b103ce078426a83db0776307449d414380ea00ec2db803f0b52139459484d507b60f6421d83dd01f62c7c23d848f097a001c001807509aa079c0f2804d1bd903ee559852f0016103a01dc04b007610d407d403b80762e1a067cafd16522d3c0c581428077012c0ad8075019e12c40eb81b918462f2401d86fd164d075e03a8ae315fa1bf401d8ad28373018c067848f037200ec1fb41b980962d3c0d38fe9175e0ab4347403b80ea012c0f381e103ca034c01d83dd0876030412b86fb0f26004c00e804c82b7033c247807507fe11ec5f840cf8b6e00fc2d484e502b6121c03a83ff019e2ffc03a804b03ce07841ec803b07ba10ec1e78003000202f2067c07507fe2c6c2db803f0b5213941d981e703c20e941ed82f1019e2d9c5ff417d80ea0ffc1ec415b8b6e00fc2d484e50b62012c81380090b7600141e783fd0f860ecc28c80630a72064c1db815b0d1e08a20adc3b3075a0b343328b5a8153108c0254055800a3f62025c04b00aa104439483c100aa012c2088c13078a123c0548ab1181102a62dd85b707ea056c054848b0a5e307a0adc1e703ca0014004804c8153012c02a80a908223002054c5bb03ce16c40258439001e079402a815b000e309402640558152144c02281e103c60eb41d28303087601540be80610d2606664fb817e82fb012c2db85a903ce07840f185bb0b6210e403181a3000a406a02acbe317060c0c21d80a90a26103c02d805f00aa2b9a054cbe302fa2b9c0cc8b1700ae02a45f381b903ae2a54137c40f0bba05aa0ebc1b902fa303457341b981522f9c2978bee833302a45f3809717c607d41d3831917de14bc022417d97de02a45f385b10b76012c032843903ea05f407b852f156601142618319074e017c0df840e82fb02a45f38a9517dd02a603a847f09a22fb202ac17d162d012e03a80a90096066443d8b8303722c5c0eb8ae700b6102c21d833300a9075e02581b9162e02a40cc887b02fa2e0a0dcc205033106de24281b500d201b60368748836b079c0f181e5090a1f9c035874282fb05f40a1419980962f8a0bec18b1681050e1dc807481f7079c0f18c04809702a403a83ad074a06dc43d804b01f6050c0be8199066201142898191031601d459f886f168d06660db80fb009601d40a181b1066a05f41db83ad00ca095403a803f0b6e0ecc0f385bb074a079455c83f505e2254c60980530022400c0268009054d05f6054803f152a14bc5ef8408828702a40db887b028629e45258003000e123c3d783c2828702a40db887b07660eb41db83a5119e050c3538b32828701d42688b9681f702a40db887b00ea0ecc1d683b7074a050c583805f14c629e428980fb119d050e02580a9036e01d40f381e103ae078c1db83a503ca05f4005805f154e0dac0cc83791602099c0c587670fe621dc47b88b1028605040da8413082a09bc0dc43798b6e16c425c436b8a5e2acc2ee840882fb02a40db8a7902fa081458f417d80ea133c0db86eb0819012e05481b700960ecc1d683b7074a05f4289852f11c62e5456a417d82fa1022059c0270141012e0db805b0166012c64741b786d606dc05480750b6e075c2d884e1082610545548b871686018c19a88f90982))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab416481fd0bc20a3c0f1812500ea08bc29c837f169a10a41c4829b1c96375c7fe8d068713143c0d4847e86ef15d406d424588ee2aac33941db98f23a6c45a8e8480cf1994033875d0c9d019e4a1834f0cca186c2eb831100ce0cac2be41a989d2142c18e407f8ab21604808406791f2250c332861b0bae1bd42ac8aad0c96144c1a7831900ce130c2368311059206a42d184e90a1e142c58c85ff0bc201d40f1812506fe04dc03f820d045e07dc0ed852f08720c7412282091d1e0b64739407786ee1a8c1ff87fb0fd218a403b43778aee1ce435b83d50382027c45b431d863a044c088880510061f8c17c880c863b1fac18e8577021e1abc4188833106e19f41a5c455080d0c764a3894512960be62b984550cfe101a0edc5590a2614e407c842913aa076a03fc5a3098607f4058800300020014008807f071212240edc1db09aa3774135cd0d1ffa393a0edcdc31d2e05a476e41a98cca0e6a033c6650c36250c18885190cca175c4a18067069e177c32740679286199430d85d70dea199430d85010a16143c27488f90ab2175c4a183110c021d743278aad00ce01d42f081e3077a0dfc0ed8a89151627c45048a6910a6240c53e8a3d12e20d3413585550351076e2ba855301b6244448988eb0fea229445988fd119621e41a5826b0353115417c831c81b7076c07e884310c2217c427867d0cb6116439a406784d20a3c142829109be15d406d8a7313e6217c4eb87d912220bfc0168067069203f40d440db8cfe196c39887330e6e190c34884a501b61fd44528893116607741a582ff05f60ddc48940db81fa210c4118755103a019c22f80da89bf2a242a88a8b13e227345048853120619fc1a582ff06ee137a37ac3110fda2eac1c0834f0afb17fc03a45758a9e1534488455385c21292136ca090aa62a244b88a8b139a214c4f8826d069615f417f857485c31bd417087390e6a196c4bc895b15391d7633285df0bad1d663118cb5042a3262160c57f09ca16ac29e42bd857a0b0403a47538a66269434a832f0c311d3e2c28a548e9314bc20447198846408c7e84651852a16ec15b82b519e110be2178651206918c602d80d4876b257c21a8630848b3994057c05b002a02c41da80af04891c1e00a82c88e070fac2d746eb8cca175a1c4c0bd071202fa364c00b0006093235dc21304363832357c8390226203a34dc9b513860f4c4e6468988be16e2342c85b10a618a441a467b9192240c314890c8ce738a471c8e1f1bc621bc6f8463d8812102c030853a8aa707640ee88068aa3077c0ed87668a97152c2a8854d0a9e23ea2a8c54b11ee155453d454b8a9615442a9890a8c6b099406243798c460f941bc462399123c2410c8eea872f31841cb8c548aeb19f43d043738ae615d44e543178a1e0c5c28c436f93160dcc1b789968c1b18dc1238b788c13181c5c787be8c0f00ac01388408c0b1f5c3bd87530f620ddc08680768c0726ac40b80290f0916f670c8e1d093238522ddcd230d9234fa042c359010916de15c860e883b107404145b187c62a822d4ca2f173212da10ec507043a0c2c153404b8096017c0da8445113d166e1f180d28b33017c0dc44fb895a020a217c49d05721842046c08d17b2023a1d2c251085e23e21a9c649074905c61f184fb0dc5015625883cb00aa0f3a0a6c0f109b2053409c404987ee01241a981708b2b083455243b780b60eda19ec021165509f604885db205a09f20dec0f7007506864fa842904a2091422681bd0bb1035e02085dd0c6d02e62c281a10a76035c02f80b90ab2102a0d0c5851361028e06480a28247015c0e180ed024601d409281a08247015c13180df02450b2e19e8297059618f419041e3869e078a231c58108c6020a2c8c05b0371050e1bd820103fe0c1c0a1458b891e1f2a2c4c0610a6207922b4cc0f13ea160421480171fa2047c1e885051672020a273c4e7040d14de16c871a8a37108c10241d587c61ed20bfc17f03aa061227dc4c309e725dc1e144e7813a00ca270c52f091507461c681d087ab15d41ea44df85f61cdc0aa421f8ad600ac2e1821e80ef15f404f8076898f0cac32a838705551216256870a8737188430d82c50a3100ee01d87908733279c1cc839b0293139c0a4446b862a01d212ec34d04b911662bc84550e19101e0ed855513f605521f7c5c307dd0ffe08682f9028d0bf627982fc8367076422c809b0af6048203fc5b300fe01a40d985d683ab0dfc0ea41d18b2207421fbcb090d190f563148672878f0f1c1ea881d022620521eac10d021e268a1e3c9270ffa044449143bd869e0df403a40d5913e2eb406a8fd0877702ac25480828773035420643b7884a04ea1d9c2df09aa045a0f3c4b103cd0eb62328082874f31dc635821518d90e962408620873f37d410c8dfc873b0f8c6514397842a315a1bcc62319110cee04181270cea193219ac3eb15990cce73684cd1ccd0bf630382fd0c69074e1098206839f073c0e943278d723c1c78e84a31bf50c2615c8cf48607148c206430186020acc15c8f7e860338f415a8e1a81b700ac06d413d8baa0a2c12a403f826a04f4284803e84fb15a41b0902a84a7094c6438c91056e3152129c25319560ae462c4253856a0acc631424d8962089e1138488848f002c00480be807700ec2c5422980762902113c03b130107d601d8b8483cf) (q (ReplayFast.packedGroup 6 0x17c1c680c4804f07741d7809b004e0e340e88b2505d61832013c02714d61efc5348a6514da28044b086830aaa027a013c54f01fa009c3e28a6f14ea299c50189670cfe027e1ba810f0365009e34180270f3e1ef43bb845706ea027c3e081dd0ae6043c090402784f60bfc013893708c2052204dc76311de239c47588f102f223a2044c07f1286199430d831100ce01dc01c851909d2168c50f88d3062e17541ab860103262e84044809b0702192c14f82a3065e0c740548b79160a014c06d839702ba04343f7876311de239c47588f111d207740bcc46102df15cc22c415d826e05bc016815d02220e9a0aec02d01fa05e42e1815d150a324c2668c8c82f330f40c58c8282bb170c10a8a8d12ea057463e416f81820474089802b188a312c10a8c42813719942ea8067128602245d0861b11a601fc18880770072146427485a30b6616ac50f831706ae08f415686010ca6026c2148ff304aa400c582826900a6036c1cb816f03e60de20b7c10d0fde1d8c47788e711d623c447488ab11a2077417f868308c215cc2a68369146d04360b7867f04ba0434125874c82df212407e8a6c821b1cc43998079046208b44238a6b004e0b8a06dc0b501b61e1c4df89b7137626cc2aa816e81b7036c0bc845f0cfe09742038733046208b44e98573138d036e3c6878905f21e3a05ac88f111a1d6c4488893112e15cc22a81df0521026e0448193052a00e41ab853902b2411c1c380a9036e01d421c8b0504d20bc41df80530216036c08681df016a223c44688911126026c44b40b582f202d41a6825d0e561ccc3678231044208b407e881e844326b44c78369064105e64e789d71392276c2a7816e821b1d6c3a3878b0f1e03f40bc40db872e04340ee80db04421a0c12587650ec61dbc3b3876904ff15cc1b2424b81fa1f443e687d50f7e15cc1a542218eda03f43e940db85fe009c0a386a30d4a1aa43678221046208b406d824b12020f4c487424b82aa03f454740db94a2280c06d88ee821b04740868607005621244218847107e15340b7c57305ed04763aa87430ea21d3417c8756821b043442e88630ff2215442888470cfe15340aa857304420a12086c4610bee1c4c38e86cf0cf20fbc41d88250fde036e1b48341064102664a1806706ae199430d831107aa0ffc12882c880ff17ac03bc6650c36250c18885190b6616ac50f88d30baa019c32787ed04960c7403b840100fe047421c40779286199430d831100ce175446985190b56168c32787ed143e092c18e816f0a260c6427483170822180404c82ed074609a4124827f050e0a241a8805303260a7c3a78539026e03047f9840501b60e24086821f00ee0dbc1b980fd022635f44a78d7a86e718241e28c7086df0dbc4d0862913a10dbe1b980fd073e18a440a40778cf611b41de836f111e1d6c44488670fca00a403b446d918e18a447943bd8b8621f4480891d03b215ec1b2c45508b1087e7288ffd1a1d043608683770fea224c45987691196243c47582ff043d043602989cd0c1229a454285c318ed036e27481a902220f1c086857501b60d92086c10d0d090d9623f8dfb1c6e086c62f42ed9286199430d831105da193a0edc2db133502664a186650c360c4403385d511a614642d585a30c9e1fb450f824b02de0c5c208809903b60bb61de85f283b70e8c143828906a2014c0c9829f0e9e14e409b8ff303b5092e3f686650c9e250c03383570c360c4429a832f024a0f5412583fe82df05bc1d740998cca193c3f6810b02ee186c4a183110a32168c2d985ab143e234c18b85d50822019c1ab846d0746092c13f828705120bb40298111013214d419783d5087102660608351032614e47f9809906c911b6332864f0fda042c0bb85b31286019c1ab861b062201d409281e3065604441ea831d04aa0ffc23681f901f601a407380f913a911b6332864f1286186c18883bd0fda05dc060806706ae01d419581e3024a0ffc07d867301330264674818b1b0d0e7e4ec89e11396277444c84eb0cfe115c203410d92e2043451e4099822603f404c4397872e1aec1cf445989d60a4633f854d05210ffe2d585b308710c761ab8251036e0cac16442918b72088432d428583be13b43444039871600e210fc203043d09b6332828b024a01d40adc6770c9d026e33f854d0cb615cc22a89fa80cf250c332861b0622019c28c409982b6026c4b78099140d026e04d809d1271056e3e686050f49044e34387510e8a027c3a5411182b61fac08981110fc505e62a684a70e46196a033c75d0fda250c332864f069e019c23b85d70c360c44287850104da0a8c0bc85ff03c601d41bf813701f109b6332861b0a02142c28784e90b4623e43ae87ed0ab2144c327831900ce11dc2eb841112861804136829f065e0cac5bc8aad00fe14e415e81370852108c2028269051e0a141488053063a0e244a7839b9c9a3ff468443899bbe376445a8c50863b014c18e815b09be15d406d8aab06cb319471488b51c7d09b6332861b0a02142c28784e911f21d743f685590a26250c327834f00ce175c2368311055a18041c480010e0e02141ea8439073614d4200810b02ee17fc2f181e300ea0c741b2815b048a0b240fb837704d90f562d382c88737140447c8319082218ec14d8e710e5239da1c4c5010b461564289834f063211dc2eb8311055a) (ReplayFast.packedGroup 6 0x5160a2804c839f2dac0c34135839e04d2036c4d10012002c1ed843b00d905465c9815085f303dc29f82f9055106ae1b081aa86ef004c1454375993a331c10a8c8c811b005c046437380b602321b7c40903b7110c0ed436986be033e2338471019d0406258870f02020f2a10fc445043d08b61168b2a839703c426d8021039600fa1b3c0170c610d962d085a309750d5e28e8484868312b40d48083081a0c2c1a043518816103422181a8869b22540c2434b997e05047174081804202021a0c00b09190cce2588486864313f427d42db85b61b5218dc4ad0865066e1f88082817b0c5c2568749075a0f3202ac6c9017a066c02a431788421072188c51305610c2e2bf858708110c2621583f120150bfe258802685f300640a142f7886212b428f870a85db020c09384db09190bae2ec818d07060e1c2f9421b8eb2188c164821b1e790b8e2af84b885c30aac1a782a6835314940d442d3884e107c04142cb89360f12164c2130c450a7e6d0825f1e550a46159872e851b097c51d428b80be108c38c8bad07a22ce402584ba850f0a1c23542898b5e1ba459a40c580be0814035844d0ab2010406281cb0a750a1607b859880f70f0c261807a84ff082c21d8257008102160028003065e1a5443d8535010a061213cc4c30c6d09b653880f50d9a2be40c240cb9ac6032c49e8d3c8197097c06580ef0df6343a065cd4f04da032c18c825f04161bf449e82d11a1e1a2c69e40cb87b610ec6a7827904da097c57a8af107b60f6410586fd040e24f421d843d087e0f7416882d305ba343c69e82a7055a08ec13980cf1a8e13243608c3d003e33f40658163020606bc09f813284f7018407a81b884f31a4c68c426d898613345598d5684d7144c7fe4269801e2d42062c0210189010e021864084bb0c1c186853e84ab11bc072424b8c42176c122c48f153107661d181d883cb10a410241dd87da2b3a0d9cd931ad216fc6c641659cba3a9c0b48d9080e307740388f08823b133425e4071800a002c055807106b6109450d822d077101c6002811d03ca09141ee824b091e0f442088dfd175234842d78e5f01de3bfc2d7818b0926125c1ec83d708f23ff40b28071063606ca125c24507ba04740058a2507ad09160028fd0845b002c800835b1436088627a8505043f112c041411d9e3607747848005001604741e883cf0336121c2978f24823b002c002827502390796405800b0c72077e26784bc83bb057c405815f1e3603dc77f8ef10e5a3c8a0edc44901050766146858e83a3085433841b79d0a03b476641a98a3a020a0bcc61d0c42141c185416f85a20a9a0aec007001604e20adcce3048236420aac083097210ac0a6c5fd0ba905261548143054d048610d81f0823b12b41dd411781e20792089cae1004d02a6054853e813f180404f411187d60e72087c0f50b1104360778a5681b70ca452940cd803e053205ec4b10e15018e00c8062816b1564231404788e6011c4ab40a9803e00840c983f914b900b61ec8117005a082203fc66500fd00a605e844f0051027e2de849d09463d9204ec6691609026e2268692813319442dd83091a3902261b382ca80ef0ccc26a84cf1ea5019e73c82d91d3d0146247802680730acc719402b824e1232014c4470105009e01385e11286019c013828b0cca186c188835700ea02240f1837f065600ac0148475062e413c18e82c9177e039c0fc801d00a100ae3328a1e8053019c013894306ae199430d8311051601d404483810fda144c18c807f04da180403b80c10a320c5c469904f0b5613a41e38053026e00e434d831d155a02d40158783005202644e2875f013a09fc3c340999ace33647fe8d76805326cc3c4802910350226332815a80ff0e2c1be864e80ef019c01385d10796250c1ab86650c360c44145807504da180433b864f0fda0c6419585130a320c5c46985ab09d204dc18e8aad0a9601fc3048089035201dc1708377048a1292044c0990a2602242978e650432087a04ccddf04323752044c39b093609aa03fc20d0cca186c013894300ce0d5c188828b00ea19dc18b805304da14642d587ed11a6193c2e883cb063a2ab409b851306560c64044800b14c201fc63c8c5118e231d4015849b0cf50226033894306ae199430d8311004e0a2c03a86770c9e0cac13687ed11a6083418b80530ba20f2c09b85130632102c639807f841a186c18b8053018201fc62681db188d01fe1068053022605a43ff807f03aa31fa03fc02d0ffd01de556811080d3194c2c1864e807307640ef8770804f19942ea894300ce0d5c30d83110c02146418b88d3143e16cc2d184e900ee00e403f808907aa026421480fb0d260ebc03480272006036a015cc69185a062c6284027875e0834029802700560774016809f01360334054857308aa0a4408687da815324040548a80821b07742b98291123a284c2a780fd013a0e62066c90f152e02a617186ad02a9026e3e98907151e2a1453f845f0cfe026a04fc02d05fe170c2b58cc7190632a465a871d10de1aac0a3402b841a014c08e845f00561fcc42a885910a62134341809b8ae6101a015c45f03be00ac431885d02de2142015c02b08be09e40ef86830b8615ac6678cc7196a1c7424a80cd0e1a036421f9006804f0ebc013811d108221244218847107e077c0bc4069851201a40738075003a))) (q (q (ReplayFast.packedGroup 6 0x35ec6d880ef06b5086e12f8c17142e086c7b3841b1d0102b67ce889d1b65019e0258067015904de02d836c815b016c6f18e1f11da07ac20d8c6480cf016c08e4055835e04da025c06706020f2402580ad00be01540d38d3b03a2355a02accfb0a5e06e402a83610e3d012e033830107920a1467d8067050a02b418083c91aae085450a804b1ab10f26056806700be063e2118bad113e144c21d818e860302b4033805f0602069c1e4438d85662192180c06700be04743768e3f04820e32056c067015a0c0421f84671a8910fe03380ad060210fc02f84471a761cb46ad443f850a35146ab843f0e510c0605680670602017c08e8d4a8603017c19f848f004e1b2a056c067015a0c0422c824108e6115c5e944739eca119e297806a88b3017c22382410dda2f4c7bc8457863e1162223c52f14f2111c2074301815a019c02f84770e5e1bb41568917060102b60338285015a0f2612086ed1c6e0e3621f8fd283d7084c1c640ad80ce017c0f5811d079204740af80ad06b6084c66741eb80be04740f583c98dda3e720f5c05f023a057c0f5835b1c7d07ae0c580ad093608341e18fe9020a0f740f5824b827e01bc0638052834f108c53c4067834e019c1258ce519be074466b424b8dda092a033c1a700ce115c1e48467113a355c69e852f00aa0dc46af446784821bb412f872f04760c7c7bc82ff0601115e0d380670792115c12f81d30dda090411d831f1952004c0b78f8087930f2469b893d1a950f2612f86ed04820f247b341a788ce019c0d38ce519c20d6c238c00b000a03520d3c47108e61bb46e0852f01ee138402a8d71091e069c6e344738dda36c2238c6ed1b6208746e44467813a115e44e845688c714ac1b7445781963582227c31108f9087608e800302df261c37487ac813b097c27782d104821cbc373823a80cf02740b7821d00ce0fc423142338c2a002c22f406780ce119a10ec16f013a08742278456843b087462586ed185505be04e816f0466118c6248c4b08db03dc235c37f09c108ce04e83f102de08cc233ccc70dda30ea0b7c15f015a08541098c3d02de312a231c3e5158e0f5c0f7815a88c3123c241415b82b61c04624444f84262c741f284e6888f104421d83c512ba0f6a04ec09d089e1184033c52f08be002c078861514f2103c223824b082210ec2f584ef0ec222e4326866500cd118604e8233089f113c230842d04be24f410382151f75113e14a846304be113c50b87750df63eea231cdc10dda338a227c25f09de285c1688d57089e0a9a230cda50e5a370a119c52f14e2123c0b584c30465117e55984e10986123c119c3db078a07be21d84110e91027604e823308be085437686b303de339a22fcda719ca0c7c5e9824108b30a74101823a88af092c376841919d1092e6d3872d1b9108ce04e821d982e097c10a821d099a261c49e86a1091e009c7bf421d9f02358418f8232813b02b410a809d1b9213344c386a1091e009c6e3409d815a08540af824b000e087404e84570932261c71f44579abe05be0b7872e843b009c332848f043a261c30e8d61089f0ab4397424b91c20cfc2478027023a3f120f7c1f1055a07bc11e86650495111e70d8d71127a38fa04ec49b067e0f141e1800308220f7404e804f041a02b204eca450bb202742ea40ad82be0882046c0ad01191116168871a887f1044102416f855a05bc277404b8096009a219c01301a90fc61098c1686b70854110c3f103e102ae1b3805b06b6400450d80ab044110b67bc86ed1a75015602a8332884f14bc3a4836f0bd62e9220ec6750fd9101e297830b82d629c427e84c10a5e29c407b891b0ac230dc3a440bd8a5e05ac53884fd04de000c211830b0179101625181a68803007c1344121842a04841f8ca0d04110fbe17282a687db13341eac6d7004d0bb607882ec878f286401343bd89362dca179c48909b60bca044c29717022dfc04443bb885a0f321dcc01d165505460a0815110310ebe2478499004e3aaa1d3c2151a310bbe07b80f105dd0e2e15684f882fb0e2c1d38ed702fa133400986e507b10eb64c3858b0f590e9e6408ed702fa3b4c1cfc4cd0dbd0e2e1c5817d1d8a126c6f54399899a1b021c6c209141a39220bec38d073200440be8ed70fbe3aca1cccc811dae05f475982d90e363b4a0beced7071a3b447608399002206f476a8ed302fa064c24783ad07110e660be8ed11d8205ac435838d1dae3b4c1cc8ed51d6632041cdc3eb10250e6616187910d9a05e41bd86490cd60cda1c6ced71d4a3acc1c682d912ca37aa1c6cea51dae05f47688ec10326123c1c68ed507323b4a1c6ced102fa3b040c9848f10d627f41c5cec5157e3b4a179c8d50916009c1c5417d873e0e9c760817d07363b520bec3af1d8a3acc76983a71d820e347528ed1096205f4179438d842a0e321d7ced309861b8a1d3c39f1da63acc2618ed71da23fbc75283a7037a189476a43a780221c6c640439f9dae3b4c7688eb3073e3b0443582d1074e1e4476a84c30a7e1b8c7628019044e123c1d6c2ad0c1d0e9e76982d11d660e7c7608ea5042a3b4429f82ad03e10e7e16c8ed6873b05041d9439b8daa37aa1ccc5b71bd50e4e2a289de871b19c46f5438b8ab614f21c4c53f02861b321bfc48f157d0df628f84ae83370fcc0cd43798a121414026436199e233d4679839319fd) (ReplayFast.packedGroup 6 0x16c07d83671d8d03ee3378eda8113023407d80890d2621ec29a806102f604ac0d98daf02b6090c4608d7c8367023407d80890a6a1a4c43d817b0366108c6a241b3811a03ec044822d025714d4349887b02f6061c2118f64811303ec025808d01120c04046804b01f602240d98268811304ac2978089117a3604246848b095a108c27e836e8113097c04483a7040d06fe0df874881f7023407d82730d2621ec29a843b02f60a5c4f48dc10d2621ec29a817b04be221c1168d0c852f21ec29a81870d2610b40bdc0f502f509ce07d804b011a09cc14b83018366336a14bc25f110e08b46824273825609cc45e845e84e7022437b845e8257345c0448d8281f7023407d869310f614d40c380ed087605ec4f4842d1aae0a4471b40fb8096023409580fb01e2117a07dc0fb1b0504ae025808d02161c9c09581658a5e123409bc5dd014d04ae68b86ed1db503ee1168d16814f03ec3a484d909b60b4a046c0a7114e029c09b816504e604ac0468ea2850b0f940b34273814e0d9c09b81651d463aa42df8de682cb029c2b481648437113410d4165814e079409b812b1b02305c10a8ec8825704dc053805b0cde23844be8ee0814f04ac0ee8137014e04ac0c7800302de3ab2095c12b0d2610ec03083db099a029c0b2412b814e04dc75180a7026e0ebc4c38eac816f057c2da40a7814e146c05b408581e6021205bc12b0136029a042c5350d26017c042832f016e1dfa095c0a700be04dc0958d1519de17ec68d412b814e04dc09586ed1d9104ae02f866f06da37ba053c27310f6108c1398693087604ac0538ce113d23392053c3db099e130c12f80a709de074c50b81af05a2351c61e8d0f02be2d32139c1370256336c134c3a7182d04ae1348693025610ec1ed84cd045a1bb46e441b3845a09ca095c26910f6108c095418780c214d434980f3050904ae13486930876018429a824107b6133c09581871af239c40af81b28257090437686930876018429a80ed025606cc6d342858256061a139c6ed1b0909a609b86ed1b0a0226120825f182e13bc11d820f0e5e0274044424381da13da116c24104be082c11d829703e50776211887a830f03cc19781870b1a19520d9c25f014e06bc46f823a830f411c19786d1030d029e12f80a6825714d40429047065e0034095818682cf126c1e1413788ee04dc02f818f08ee059c09b805f00961cb40b2413782ce012c3968d9502ce04dc60b8457047a063c00184230bb63f441e888f90cce060a09bc167063e012c3968d9504be08ec11e8f0d026e3c8a0b2c1651e19067e10c81dc82cf012c0cf811b02ce146c783419f8236059c02f811d0096146c786416782ce046c02f804b0cde3c6a0b3c11b00be012c08e81658cde3c8a08dc04b045a046c6c8816506ce36320b2c04b077e06ca08dc22d0096046c77e824300963bfc02d815f07c6047c64384011cae034c780411b845a012c08d816506ce3c1a0b2c05b009604740c78f0c823708b402581671e360f8c08d876b01a63c7a08dc04b02ce3c6c0ac805b09de0a341688c8d0556003c08d8c0f0632144c0b2416780b60194025825f02be305c27782d1097a0cfc155849b092a11e418c823b02ce09cc1a48fed033d090e1b38ef8845b012c11682431b22012c78d804b1e0e097c1348fd107ba108c60b83d7043210ec64684090a4614ac0cd4269802628ec6464243845a012c1218ef9009608747804243845a012c1218d8d009608746ca4243845a012c60b826904320a1468f8c310026090c1ee8fd0850b09a460b821909de0b4402582851e1a11c40258f0d054e0ab46498e010846004c0c586dd02110a162778c17099a3fec5a287ad0a2e14541f483e70dc22f0c5e7426980963c2410e8f22845b08b40258f1b07c60efc1e1848f004e0c9a116c04b045a3bfc1f183d9099a3c02116c04b045a364c5858b0f19ba1ca41f1841508260f5c1ec857308821314379422d845a34841f1824387b21334692422d84be057c60b84ef05a20aac18c823b047a2f0c1398243026e2ea47918ffb0f5a132428b851507be1be209bc72908321acc20888f91e4d019e15e85ff0dd5012e02581e500cd047e58e843b081602ae2088ac680cf02ac033804b0686047c02d8137182e08541b38f92826f19bc3968fba823f35bc0e88dc08157019c025805b045a047c055852f14f203dc078840f084a3684738843b117102ae08f804b00ce00141168269026e02ac6d74269800a02ac34c411f80ce012c2c8822d023e04dc2b48dae826f22e412f843b142e286c7c9411f80961644033822d00b6056409b8d7d023e36ba09bc25f03a6305c10a837508023a4a08fc017084a286c08f813715ba0c0c0748372845b016c11684470cde37043ba86fd1f7508b602d859104d208b43378dc106ba22e2134c1eb1ef20a346d2422d80b608b4200866f1d2508b63378cc6826f016c0ac800f0802046c0788da504be303c21489f506e6046621d865c815b095c10340678096019c08c81e50159023602d8017084a286c08f8add011a08b2056c04b0ad202b2074c711075603a2056c067009602b418f804b00b61cb414d82b3072e38fc60b866f1ad502b618f872d05360acc056805b02be19bc134801f1bbd019e0258569026e019a10dc5c9171104de0f2804a80cf012c32f804b00b6019c09b821b1b42)) (q (ReplayFast.packedGroup 6 0xf8c03dc07b07b10b3e71e80271c8109a61348e22852f00e47d6426f9f3a1c6c65c42539e6634a470286d31dd108fe111900c841f00440de41f18a62018413741eb9b3200e46c741e99cb600e4732412f855604bc0c041e782d60e4c0c941d985b21c220c3ca77030e28ca0d9c1ff17fa08020d0c865130a061e156859482ff09dc178417b8a1a04d20b6c4a9068101b62d0806c813f0efc04f4151884e292a0a6c42306bd04f614081d8822303c409e40b7816e20f2086c4230bb502be2108356813302bc0d040978aba05b2042c085030d00e60f4803880db03dc290806d14e101c67408cb50db63892033c0f500cd01b62b1817e80cf1484257406587ba1eb201cc04b0072019c032403980e2026403680390096074c3768171041d01c604c809680db01c4032806d01321c8439688fe813308543388064812f01b40258e2c80e32304032c06500960e547b84065872a019402580f700da3e9a032c065021a012c03880970bca385a04bc071042a044404b829700ca00e40a6809917122cac0f3825303e1053669b8b891945044604b829700ca043401c804b077e044410a83e3130635045c4822b035a32b408581511c2d044611f821313063e0204bc6ed00e30bcc032c06506b6012c01c807103d606ca038c04b029a0b847c540658096053401c835b059e012c0a6809d02fa01941ad872f1c5e0ab415c809705523ebc1a98070821b01b4025824502f6043473b821500721bb46838b8918de0fac3138e7a821b0a5c0bd83010dda00e4025810d0dda085401c80210132015c19e8b89001a04445418ca2813334dc0f882ff0131043669c8b89034e0432181c93319490c060bd82f2809314cc02489a485e7012c7b8417b809605ec1ad8e8a82f70a5c1ad8039009605ec7c5833d1a9e0b8671786d305fe3eba0bdc04b007205ec167c1a7036505ee025809d02fa38bc202817b1f5d0a5e0a6806d00963dba0a6c06d00960d6c7d340cb8cca053204bc48d0912144c2478ffd07163fa2036c06d0096025c0e885c51c65025e036809700960a5c0658e2e852f1d04717831f05660a6a036c395012e00e40258f7101de3a2c0368fb0812f0e5404b80390096074c0d940978dda012c04b82911c5d08fe69e8b89195106ce6a78b89197d025e14b80970072012c11f83bf1ee21bb438181b2847f0a5c04b804b06b63ec40b783b300260d2a095c3eb1505025e14b80390096025c7398f71067a1bb469c409786b600e404b804b1d1604ac11f817c82572fdc5f98fb1099a3fec3d6898702560f6a14bc29700963dc47b183e300963dc410a86271ee90a5e1ad804b1f163ec40468e2e84e701741fd4269891e12740138f8c848b220407788cc813f16f404f849b1ef5090e19e804987ee158c024423f867a08b6197869500ba070c5b78359166d048e8238695060a0b9c09141d38e0208d40e94211899a133c742420f9c4633e41dc8c5c83673d8c69c83b91949023626686a68073012c04680391ada04a615987f680730234025803902fa06cc12f888703a6081c10a8e8b025232fa0d9c08d03660acc025822d0cc6353a0d9c1b3009633e20d9c22d011b012c046804b007205f434a9047055a0b4433184ef1b71046e1068c16813b14cc3a98695208e0cbc32983050cd20b3a01cc04b0072046c07b809d011b02346d1411b809600e404e81b31b6e046c6de41b3811a03bc0d986fd113a3ec20d9c00511ba3a240af816f10fd056e1f5815a834f0f941ec84c312ee120a09ec01306120bdc11384a905d900e60258039027905ee1be82f30cca123c25583c505da10440a6415b8c6626f201fc03f091100e601c804b013a043410981f1055a023415382d11a25043665f835b1949032e1598a32813b019c10a898503a238ca033ce2f071a3ec201cc0390096097c49e8a171f6100e6025808d00960d6c277809d05a20a9c15582e100723a2c37e8fb080730cac025815900720fe400f8fb10196043418e8067059d00e602580391f563e9c10a835b130a3dba01cc039009604f66dc835b1b4607446b6412b8a2e145422a84f10a81046e266847b091e009c6dd87051ad900e6025811b009600e2046c89d1ee100e601c825f011a285c7b8403982b2044c0138319091e261c7ba80390535046e1ad8c1709de084410782d1054e0aac156832b03e608f411f806717ee2fcc7d78fb11ff6401c4c382dd0a2e145421e8490811b1cb41b88fb480e3009c1228bab0cca23e4192813c80970234297806b02360234025812b01ea056c0388ea28257046c046852f0096123424581b909fa000c030812b1d46108c3a4834108ca3f42095c08d03720184025852f0916123c55f8ea882370234297812b0236012c396808d02f601c4786417b80963c3422f808c82b7002c0d3411b811a046c09bc52f0257069c005848d0986108c0df411b8096046c6c6812b1cb21bf4786412b8096046c0468ef90a5e04dc0b5411b811a012c22f807180161854038408d811a012c78d812b191a046c02f89eb0cde10ec44f8f06825702340258f1b0236017c33783771e0d046e08d804b011a364449e8f1e8237012c0468efd0236061c75340fb87c62cea044c0c907d60864019404b8096026c044404b8112119c044804b011a04ac044805f0096023407d412b8a363b1a044c089068602340258089114e) (ReplayFast.packedGroup 6 0x1c6c01a84c30d3239c4168813f16bd01c601782cf00e2009c25980190fbe04ac2118fd101960ff2095c027096612d417f848f0cca055433a87ed0a2611f47d5407180e223043ef8f9d1d0a09bc10c89eb0dbe0fac51d828d05a200cc21d84c3006a095c1238db280e3009c0018001000a01c40dc84f5122e167c1568bcb05320a6c51982d106320c7c09c86190a6a3932038c2e30256042c16b871b04de1354038412b825624f439685371d9236c40248e8082573e74742821902550b8e3328027028e23e44ac81f90c3a141c25c85570bbe1fb2123c0c7027e091a09dc42302750b3e01780791f723e9400c80af08463f4438c83d107fa12d42d284650c79091e1238b5e84d73e644c38fa4833f000c00281b8828f0ffc17140a584be0292017c02f028e067c1358c35187209ec617872d187d09ae0cf8147005e09ac65288c106c207ba135c26b046632a2135c27b118209ac3968c79199e0abe078817084d731a407881711905067e0a3802f04d6067c69c83e507b2130c1e188c1091e269c685426b828e00bc135819f059109ae1f288c1033e07be23b83d909860f0c4a4848f02fa1224243831f04d620020cfcb1d03de2b1a0a3c147198a051c7bb88c11d223ee4396893d05b205f413f8dbe828f051c657807919a9051e01783e507b20e9c08f402f833e00bc6538cc900f30b647f18239041500be0cf802f077e01e40b08361078501e6167816707c60f841ef8c3d09360b2c19f8415166a261c23d8061195a130c2658c8512e60c7c0c58fe9053a041415782d1027e051c0ae8079156e17e2167cc5918ca0b3c08e419f805e0f940cf844b1c5a0f0c24784a3004e3ea2225c44b089e34ec6ad872d127a345c04d8ce2889f0f9458e811f07b20f040018453082a0f0c24f83710ae623043ef84d70dfe1964336844101121ee2225ce19023e38e4167c0030fbd067e017819f07ca0efc142c1610785067e1f28167033e1eb4680419f87ca059c08f83d900be133451683c3091e0b3c0cf8d72805f0a147be8285077e3eb44608ccb07ca0ddc017805f1b890a16142844b089e0efc0b383e30485113e4bf8df288970efc227806106da112a13fc27f16390a167108285195d113e71a826902cd112e08f8c66888f126c14d831903562e520f1c0750002000c0e281cf03c6262221fcdc10b36370a21ecdc3130635f20a1c143055100be12f83d91aba3a64017820a885b0ab4213ca47182d109600f81ec88433684651828d1ecd106e49e8c171f62086466144058386008409940d79b923a6c06b8ee287f7084423f43f79f2e24f46d743d59b6e36f46dd89871b6e12646d64063886a09440588aef0bb2018c11743d399863ec40448d52879336dc1d68dbc8773082410382d104ae0e3a1a4cc4f060231ea181ce9913063f0a164cf7506063dc20f5c0250591069607681a4810316cc040405580aa362c1a4804b03d50d2602a8d96863b0a5405e405587920154777820380623c8202ac0551de2080c7758349157d080e18e8eec80ab02f402a804b07a901561dc80bc8063012c788402f89860b44064802f07a600cc0188203027e0154050402f85a2032405280a3040606bc4d7802e87930f241fb8137017a0fdc1e480af084628a4794893d1de637d43588ea087ef02f477683d5927a3c5a1e4c3c907aa097c02580bd0b3a3c5a1eaceeb1de208cc77643c9817a3bdc1dcc93d1e5101b60368ac0872f05bc6de418f8846063c00183cd072e0f421d9c46303350e5e1ee839686830c241a043af9aea33ac4548dce87570f8c33783d9074f0f0c005897a872f123c22783d686833f4438c842306822e421c9c06101a90df62fe808286ef3e6408f8cca815702ac514437594321382074c0e90ade1c421a6c461004d09a666283e51f21090e66883e51f3d011e023827c8357144c1a641a59292269429981c30092136c26c82430ad9037e06f8566812f06ac0d280970ca501a6013866500d206d20b0c48f004e0584134437384821ad21b8c48f004e027a1b3c4cd0c5d0d861f183e5197d0d760c685d886af14ec02f85a5089626721a9ca4d14e10d2e07981ec869337d424d8eea85070a0c02042bd87420af219ec0f106010af61d882e5057900b616f802c867729c456b816a86230f9403d43058a62122c24684fd09ca161c2e0430180be3f5215ec2bd054d09e6349843b163902d61688278810311bc05a8080814b0324052421f80be087c2074101800a002c18240af88461b24057810085c30c447fe40bd817a3bec18082e11e263c4478283e30f5a3c5a170c2e11e250c0605e8efb1dda3c4c78c8f1706023c446fc84cd0e0a0f5478a43019e323c5c07b83010006089c24784a91e323c5c17f8f150c660bdc4998c8b0c160c2432b833a860303dc4998c8b02220fec72d86fd1b1d00ae254802a817b0c047748ef1067a3bac05e8eef1dee0d0c77980271dea123c4c343439dea1334350433d817a3bbc18ec21d1de902f607b80bd1dd611ac77b40bd817a3bda180c04b1e06012c1808f251e420c7478783e302ce380a18ec04b043a3ca2180c04b063a3c940258300864f0dfc538431d80963c94211816d0ad2081464a8d270112365a0b6c42300260c240b683d08203040444f430585160352141c28301010b861708f0486030b8478742f380be087c169840a85c3)))) (q (q (ReplayFast.packedGroup 6 0x10c0b181090986059c1ec41098316064c0b5848f0a2604241c58ffc82cf18041f584071f15058e6a3893f1a95052e30080f7196204c62978ab31582130c48d81be8123318c6f083e501a6390a036c06d19763e944998f9e80db03dc03d81710485010e04c806d008602c4061820d0446089415f807506521f7439f404381ee01b45c4814b002a06f405880c304a208341118225057e01d40c38043065619dc1fc83b8808703dc5c483f903ce059c26d84d905ce010c0eb809080db052c00a81bd02c60624823805901a2269429989490262151456d806c833b0d8403d418981ee058c1968189029600540de80b10186094412e879d051e0a0406f85d90bae10dc560819d033319142f9418982c60cac39f82d1171a02c20c3c6bf06a5059e0b382c103cd059e53885450675037e02b80150332037c03a4163802a06f41c480b104a22a443ce414b802a03dc113838909520afc15d8a9300c604e4263831b0a4e049c0cd83ba80c70054031413980ea066411f412b8946184207dcabf1ee1036601980d701b2063c7be40d980663df47108f6d02ce0f8c7c140d780663dda059c3d1079e0fcc18b408988460f42034c01f011100ce0598033005e01a4065c01100f31c642118fd107ba0ecc1eb8b39056101a64608033005e0044012806902fa0c7c03c85470e5a0ab46a9868f053a08f416a823b04b238cc7fe818b1fa6058c037845b01b21a442b886bd038101a60178033118202cc03481a102223a3a034c8c1006600bc00881a11d1e007c34683c9182e08348068aa515962da40a582cd061209240928068816702cc01981ed006600bc00881a105ae035c1a080ca81af01e46e840cb831e3b7a059c03303da026e030813a80f302cc60b40338066032c03c8d431a9624f43968ce10136345203cc8c10066032c017801100f238a407d8ecd063e3ff435885131f422eac3f6866501ae009a07dc159036e3a142128f8e81af24d41a786770661032e06588c101ae01e46b082af1a21035e03c8d611a0216fc6ad40cb806600bc00880cb0fbe230406b810f0a5e01ac07d8233063e0a6c2168dc881f73b8c1578e5281af07bc1f18fb0819700443ef88c101960c7c14d82ad03fe0804106823d182e035c07d8d731b8616fc6e440fb93aa08140af88ff08223f4a065c0110fbe032c06b80fb02560f8c3948167082221ec6f8412b82be3b8c71f8061088d03ee76e8fbb01f621ea06bcfab1f620f8c14240cb855a109c3ef88c1055a236c0ff8201053a083411e82d1179e032c1f187290dc60f5c1e185cb0826105427585730d0228c417e40cb840e095c06b40b3841a0c7c3f0829a806700cc01780110166236c7f18d64816721946b24033806600bc059802f0022230423b87df1f920f8c39486e307ae0f0c209841509d615cc26b86ff0cda08c42208c17041a085c80685f7047a171c5e7868117f100ce019802f016700443ef8fa4806700cc01780110fbe3f241f183c30936391a019c02f1f8600443ef402f806600bc0598ca3019604ac6538137194904ae00c816f1959032e0198caf016702cc019802f019604ac17f813718ba330415b8865198504ae095811b833e32c2065c0b3006600bc0658139075a330c0ee8c85063e0a6c1568187154a046c626418780320a2a09cc1a11991032e65980cb02571f7c65c40cb800632c408e8cb8816700cc0178cbb03423352052c29b063206aa019c033027202cc00c80a5026e032a052c0a5059102ce0528139006600bc7b48f6301660a7c09540b39c2a3dac3828f650b320e7434c40a5806604e401780a5016604dc083c0190197108c38c8fd107a212ec2d683fc816702cc0178033027202940d0841b1b7902ce01780330272029405981a11c6502ce05981a1048e3ed2059c0190d1a061c0d08e8e814b032c16780a50506062415b8d6b051a3892052c27b00c21a4c083843b016633dc0528d6a81670adc14d831901660fda167c2cf013637a43968e28859f026c14182b703130a6c432831f1d99041e13d8f95023a3e82065c0cb1f1a388c358817d1f1a0adc14d831901663e244d285331292194c333859681670adc43285e9093a144c0838109031206040d78db304be02cc60b41ab800a000c2f4849d0355032e0658283048e388a141cecb0e5a3e82123c6b102f9032e14188c11c46032c07680210386091c3ef8fa08507388c1418f8d056e28cc73e4283800a00040e18f8d048f0adc36a829b05a20c6431b813316de140c1234139805e00cc09c8283059e09347b642d780be04ea167c139005e00647b6428382723dda123c3a902ad0206226820500d602041414139827200640198247049b108c38c8fd107a20da41fe4247827207b60d08fb8827300bc03c8fa481973a1474189ed1bb1022607681ec80e310c425a83d0806701c4065824705fe093401384b3096a123c17f8665059e00ca01ac67502a900ce70c8f79043227ac36f83eb1116022451d871b006600d421d84c31cea04e46d242cf88fa144c20e8154849b006469d816f1a81091e0658019048e02bc258824d0e2e0f3c07a843108560ff42d184ff0a7a0cca123c0cb00e200647c3816f1ef904e612b82d1048d032e0388139005e3854167847701963d9a167c027091e3d944c38f6a827301c40178f6c825728ec7b340cb88420cd410c86df1116) (q (ReplayFast.packedGroup 6 0xf4c06d405d865e0cb45b7805d0301036e011904705a2064c00c8209041a28e40c680db00ba0e5a0c9c0230032010c0c980ad833603cc1da8097033a0cac33b86550c9e2ce429c83650b020f442e985cd201a17cc10680ac833b05cc0c4818d064a0afc3348362833705cc00c832d03120cac33b84c70556193c59c8383033614e41b2858107a217342f9419b96720c24139852d08a2066c2f985cd0799064e0218fab1f4e24cc65e4187857609dc1534181865a411c34a832f039e0aec1c282f082ef2e340fe4167926632ca08ec32b05ce1a2a062c0c518b5037616f8e948047037404c8022818b32dc3828cb8807b0a8c150838e804703740b3802304520b0c0628003002200143c882a906f60b440bc8355066e13bc01e811d1ba103160628167004600ec55d80ef02be083474389831f4903ae08e8db2807b02040358205089a00f40bb841f1325031601180dd0086030600c81010075008e01180c102ce3914715804f8932261c72340238182059c01180dd008600440758011018a2e5424d85130302305c10682cb07860cfc806841107ba001c204804f088609c20c0cdd10e0a373a075c05f00d63f5c28980ea80cb01947e840c181ba008c021801101823f44211839307ba0f441a382e908110306008828a8047059c011801903020302016ce2918b63764108802c8303008c0b380dd0032000c02180c511c204747e540c59f46127413540b9810201ac10280c50ab202e41ab414981d6144c207843b097a047422e83d704220f9463c40eb972a0fea011c1670302008c060ce2b18ce0e64723402381ba0604060810b01de0c040758c170046291a075cdb5069217c46e7402381de0c0415682bf057603ac03a82e70046061c12f8951182d03060b3818101ba0304005815f042212f2060c14903020ab415d82bf01ba010c0758075004603040c3825f182e13bc10682d11209061e6da83af1b11008e194802283070f340c183d0818306b41c882bb09a60afc02f8fd700d60814226814f09c6156428880eb083e0bcc2c280c08303093406e402380c20d2c0e781c7038a008a0b3c04302ce0604008803b157603bc10683028303010c0b380dd19960604005810106ed0606021879105a21c6c7de416782ce010c71d8fc102d716c47de416782ce004406e80431f323f047de8fc30c663f4421183dd07a20d7c2fa85c682cf010c06e8f99003209320a5c1c5039d037671a816b1f22059c24d814b02d63e440af803b002209a41e140bb98ea1c6c749401d80ae037400e82650175052e71a8fb7029605ac7c8417385762baa05dc0bb038e159a0b5c01902ce05bc7dc416780863eb20b1cdc318920e746b7407b9bb63a3c74487051d1901b657b8afb07a1010e021806d021201ec097c0f7065e2694299894904da2bdc097407b82c600640368109008603dc1138af7003203dc113838902e60aec25484ad037a04240758075149e0ca40c0852901060c24215807a825f0174097416382c607c403641639f2201b40b182c30d9a0ca407b8067041e04240218167057a3ee41b080d31d21059e03a818d0bfe297c1ae8281087215942d28b130be5058e7db806d03e23e4471a814b89462afc7d94109857e0c8a036c06d029604dc084414b80da00640de814b021304240be40eb84922a42060c07501d609940604109808601b400c8109026e0e2415680f7044e123c0de813100da0064084813707120ab407b8227091e058c7f48e2f0c1e38ca0b1c06d0212010c00c813707120ab407b8227091e353c3078d52821301b400c81bd0212052e00c816d049904c67188fe91aa10426036801907120ab407b8227091e04240218d5482133fa471a407b879a2a7c2ea406d80f601b410781091d96061c036820f00f63b9c084c07b00da083c07b8109026205f2084c06d00f604246f985b11dc904261078ecf080e05f203dc06d041e052c0b1819302d6010c10780f700f60f8c6af810909860f6c21d81671f5d064e036814b02c6010c10780f71a92389c08484c307b610ec7c681678a5e1d2448d8ac082c7083c7d180f7041e05c47e3414b80da052c0b1820f0022064c0b3840701ee05c47174193808603dc0c98cfd08da33e20c9c76102e210441b58d4e82c701b40a5820f01ee04c40b180111c463e2c5f0811b07d20f9c08484c307b60e247c782ad0c6618b4315860f05ba15e4250869e831301d40c6823e82c7083c02180f70262350a0a5c06d0022010c07b814b02c6059c0b88e4082cf22a4156838882c705c46b1414b80da38ac0218d4d002203dc7c889d51b6a305c1c4820d055a403411e818b02360f74125810282370f64261810880db046c036814b02c6059c0c3cee1064e14bc0be4167837a067c0be416380da046c0a581630be2059a0b1c1d51542314a0a5c0f718fe052c765879105a21c6c764414b9d920fac10c88c31d99046e036814b02360c440b1416b9c7a11b4718416381ee05c466681bd033e067208dc14b00da03dc08d81631c4e1e44168871b1c49058e0b1810909861b7c7cd81bd033e3e2a0b1c04301ee35246a384450f21046e65b811b0379052e036814b0622058a0b3c3e501ee0dd471789331c65058e0b18c61064e14bc62e4163808603dc251807b02e230f47f482ad06c2067c1c4414b80da052c0b18e25126638a20b1c06d0296) (ReplayFast.packedGroup 6 0x1fb432781250a71022e332802704a20e942eb84ab0bbe049c3f6407d8cca030c05882510bae0b142ff822e80f709fc05a86c080eb04940a54065831a235c0c44047803a00cc023801d1ec600b40328f7100db0dfc0134065803a3dda02ec935091e0ab47f44047803200b400e8033008e05bc7ba40479ede0bfc7bb4043844a1e0201bc2b7014900b60168099003a00bc0198037008638640088e1b1c3e133437180651c29010e00e802d013200cc01780370046010c04f83c307c63e047bf87051ef1010e00e80cb1eca3da43828f6a806f00dc00e802d013200bc02180331c2a11dc70d8e1f07c6166c39e83751c41010e0088340806f00740168099005e00cc0b680370086011c1198f7e808f14bc03585b10ec23e046d384110dfa13bc0a88e7705a20332021c01d005a02640198f830b623e1201bc01d1ed611dc7b6852f00d6368437e84ef0d3239c416881b9014e03342018150805b00b402380b1041a010c01b8c1707a900de0218251003a030c49580b1041a0c34166835900ba0054156806d006e151c0be406d8126151c02c817c80bb007460b8da28087030c00e80b1061a0b341ac892b04a20054021879c808f00b4022c01501620944031843512be01f4023404380ae022a01bc0d1006e406a01ec3b1125606ca016c01d00663dcc0168f631c2e16c47b8402d805a0074019802f1ee6385c7b8803d1ede1c147ba403d803a3dcc0888e7300ea3dd2016c01d01ad008e06c801d8086008c00e82c3005a030448b8003001600ea016c2c30cca187401389550d3a044c1958325005a051c47c828705c62aea016caa5062a078200ec01d013200740168045004605cc008803d02be0cb44ea8189065619dc15482ab0c9e0ab4168865709de220c1b38dcc807b010c01180850022017414a806d012e067419586770c9e195c03d803d012238e416f873c807b008c19586550a260824105820d04ae08e40ff8bb10079024616882a5055a04ac06e8fbe80f73b6c76e859b1c9d01b6011805d02e60044021832d13aa062419582ab05a213bc21f8d7c808b00b400e806d0086008c02e807b004601740b9821107f612f4289800b098e011203dce7f1f2a3e5c7c9807585be18cc392402d805a0074036809100f6008c08e80bb031a03bc19680750bfe175c056841f017e1a2c1688209041a082c12b829301ca01ac2268198817f008c2ff85d70822192405f806b0bde100c12a829311c2083460b87291b8d0246036802d00f6024434582d1018a1c6c1378e250e0a3e6a048c06d003a00b403d8023023a02ec0c680ef065a01d42ff85d7015a192405f806b0bde100c12a8293041a305c075407b8046047405d80ef065a02b42088043012201ea05fc6490c8e103c2f98003050207f205dc0ef021902b603a85ff06b9024639485e7078101ee7cb81671f2500b600e806d00f6002c048815f00590246011804300da0e4400e81ad09c601ec0568009000a002c04840ad800a002c1d083a3065619dc269814f045e1954327851103fa148c2e981db08150246021817f01220aec0ff82a5041a305c103843d04ae02b2048c023010a010c0c681b303fa08343ce8c17027a10f203dc01d0086138c011806d035a02141c8832d01b602fc05d807b030e000c016814911c20242016c1490059036e1d0832b098e134c0a782ab0a56148c28882d30106076c2fe82ea817702ec05fc2a90f660aaa05dc01d00da010c0118085065a138c0d6839100f60aec0c382a700060004168820b09de095c05d8163015b01ac226861680f7134c0a78075031a14442ff85d70bb2199c324864705a6076c10f81cd0b2501760b980ef023a01161968188803b01ec036804502e60044011805d018602c412882bf041a062400e832b023a19dc0dd83b880bb008c008804300ba002c00480ef012e06741d1832b0cee195432786670a7216942d185850b020fd40a2863501cd0176011817300860e4419681890656047433b84c70556138c32782d10706199c81385810be6173c5c6900c808b008c079807b02e604240c484c70a5a0cbc82383870c9e0e0c0088045004601ec0798173021206248238387023a0e0c168805d0302001c5c680ac808b02c41288059003a038c22885f30b9a09f401b8044815b0044806846902a501ee036807b0162083406182bb057e0944011879d074617fc2ec8411015a037c60b8dad0e5236e2056c7dd208d01ee011806d008602b40018001000a040406d80bf02c201ea06dc06d0046036c05641018046001400080030086040405f8f891f563e9c2cd8e88817f0cb408e80bf021b0aec1f740bf80ea06342ff85d70bb2199c1ff8b2f0aca10e40ab85a509ba04d413180be8203008c06dc005065a000c823869503020b4417281f903ee078c2ff85d70bb2199c5978999052502b6056802300da010c06d816102fa01ec077811d065a061c03a818d036617fc2eb82ad0cae184409840db815a008c036804301e6411c0c382d102c201ec08e818d02ed01ee59a807a815b01b40218f89197a3ea47d38b771c5901b60118043003201b421181010306061c59c8667098e0634086406d80da008c00c8043015901b60c9801900da03bc0b782891d1d01b60c98019030e01b400c81b3055a018c0b7817d1c66354c3638fb480db008c0318019065a01b40c9818702de))) (q (q (ReplayFast.packedGroup 6 0x3d6a002c159000a327464f80f701e2325c39d891f18d90016002806b0012007c078852f1cdd002603581590216086c00f851301ee14bc7098f371a6a0c7c7fe4005801600146cf8d9b0a5e103c3098d9c800b002c002801f01e239bc30a8e68800b015c00284d51c2100160d88009000a002c1ed83d908760f7408a840f027e144c0268169018e08e405040578362002c02b83db022a10ec205840f0822144c1e280fd0321015e26a801f00163d8430a8f58808f08541098cd0803f014c00f802f008e0e3401c81d11f91011e0298011008e3c4c0258f24808f014c01780570b8a011a02bc05700a500be0298011017a014c01c80651f6601940298047005e00e47bb806706b600140b7406780723ee2032c053008e00bc2b4803900ca08747e4406580721bb410e8d64803f00bc029801100ca012c2b48067003e39043768d0280cf019402980110096019c7238985042a3902033c053002201940258e0280cb014c03280391c6901960088df8806b009c25a86650966055401a852d0fd9014e023802f031e011c01780650026014a032c047005e01760b78f4a809f013c0178047075a3d2a027c02f01360174027802f0032108c7e88719049a01c41b7896d07f901760178019011200bc00c805d00ca123c0238423146a102202ec04f005e0064211871906be178425d8beb16721022027c02f0032013c03c805c80cb110c224808a80bb011c7a58e09130e1c142478032809f011c02780539e963d1c1cf8c9a809f011c01783b7009e34c4699839f1865013e0178019008e014c042804f043a3d6464f8e110dbe01dc077808d00760ab43638f5c80a700bc023801903ba013c10e8f591e6a327c708831f13d63ff421d851308461022027c16f1d75011e0178047009e3bbc0298f5503ba3d12029ceb51c1600640298f2f063e3d1421185691fa234bc1ee82e107ad014e7aa8f450182032c083404f808e3d140238e0b008e00bc2b48d2f1e9e09041488f2f009e1b4c0f98f51055a014c00582a702f219947aa4053848210cc35a8c9c809f146c0174047808e00441014047809e011c01785690022012c3768d5c809f011c008804b1f79011e00882971e2100c60778220805f00c40178047002201fa018c031005e011c02984cd009e00e410a8f91130a3db431f822080a7004478680391f49013e01780470022013c7824031805e011c0088f0900723e7a017c047005e00c401c8fbd008e00bc01886ed0072357414b861313e900c6017804700a600440184053808e0044790802f80a6011c017805780223c5c008804b1e5100be0298047005e00e47e483e30786123c02b40538832014a02bc663042a187a029c04700a2133423d849b1c810146008803900963c4a027c0470022012c7874047808e013c0178f4107da3d0a027c047009e00bc1f6806d1eb1013e7ad83e30f5a3d82023c02f1e763d3c1f183c300a23d52017c04700a6004402b804f0022020c2d8802f00723ef402e8429085d017601c8fb2805f004402a8f1b005e3c4a02bc053002201fc02980570022261c35c80391c5600e424e8fa280af00447148f0d1f42019c7ce4053904e014c02e404780ae004403480471c1e382c3598e0c808f015c0348011104e281402b80690022019402b804700d102360a180fe808f0044359804680d3004402e405780d2015c0278083011a024415c84a3157e1c143978d608123015401785b11e250236041808d1e3e27b405e408d807205aa041c0831e3a00e47e04083893616fc4c38fc4809f013c6ff80391c89013e0278e371bf638e410a863307c6172a027c499009e2afc6fe404f8072013a034c05700d237dc01c8e2a80d3015c0348f0b1f361bb46a4406980ae01a403fcf0700723e62034c0690e0a3c32034c2b900ce1cbc6a34067842a285202bc05700bb3cfc7a08e070e0a3cea02bc05700ba3d5c7ae84191ea1017602e80658b623d3a02ec34300ba02347ac405d85720f8c3d681f3048234ca029c05300af382c70684191c21014e55f8f4f1eae011e3828f5880873cfc3788e06807f04dc0c78e668067009c7a4402f8932017c1a2402d81ee0d6a014c1230459008e0108b8900ae019c0e1803f09b6136404180e10051007e00880bc8037006c008c0470132004200ec0f10801004600e8033003a004400f8e191c3e01a4266802306e211ea00fc01d005a00bc02180471c4214bc0484011805a00740178043008e01741df8065004e01fc048852f0a4612e402985b30746004400f837901ce11340e48bda80a700b40328027008e00740178043012214bc02e83bf0a4612e428485050b66004429a83a301f227540738053041a305c10487151b5102463f683811755019604880228087004402180648123017400e804707563e0a02ec05d00d300b40118027091e199400e8047005e00440218935058e062433b87ed0a26148c29581550e3211f47b2405d803a00bc0088047005a02bc0348d371d7e0244332805d004d024600e8f6c811706d4059406980d203d41824047811600b4023807d1c69022e023801504a2022c0ec802d1f7201f6022807c8117011c022801d1ec6022c0488f6f093603ea048c045003a3d8c058820d1ee211dc4c1824502e1022e00e8f7480fb199401380c30162094403e808b0bb6157c16382c5044612e409c85a30cee) (ReplayFast.packedGroup 6 0x84c541400d802a003400dc0011e99005600f84a905ee0bb4006848f0bfa175432b82ff00023d247a38f4b0c66182a006c001000a00440068039003e0bfc78a8f1707363c4a006c01f0022000400284ad096212a41af800d042600140128fb70bfa08ac7d984b707fa056c7dc400d800a009402a81cb06f9002e008800113fe3bea000c005004a002c0008003001a108c1e88719079a0ff421185ad0b4a033c232814d015e18f2006c00b0002017c02d8003000e001400680111e8600447098d351b3e3af4064818b07ca2b3c1068086801b0014000805b0016017c0038055001a384c69a8d9f1d7a09040648548801b000402f80148003002c0028025001a0004010820503ca02e42118f4300360cf2000c01f0002107c01e81a901e213642448007003e00f429280010852107c0d484d9001600140128037035a0954078800d0a1204d47a1801103d608ac021403d822e007a000c005004a002c0068007003e00dc1a884d901e2102c224803d026a3d0c008822b035a01541098001081a147422180e901ca010e02187dd0151010e19c86610c0500f600f835101e22e4a01bc0f1084609d406a8351000213640bd802c802b00bc02a400b802a002c0b2801e802b0054011c0f1003d00560dc801e800f00f40038015004600d677681291c11008e00a8043007200f4003805500463c446fc8047006a1a3401b8f14808f001c021803900aa001401e807b1e09008e07680228087001401e800703a63c62011c0490046069201ec041000e00f402a806100861704298843b175a00bc0284043800a00bc7aa811f031e3d0a017c1d30009005600a804303e200ba021c007002a00f402a8029000a3cdc1f88daa807b001401281e5010100a6002801d03ba021413c8f2a802b001c00a803d00aa00a478c403d800e005402180390079010e0038015000a3d3407681211f6500f6003809d00a500567bb8efb00723cb2006c11f0009001e00380470019003e008827b009d00360088f4d000e003c00280250086003400a803d009607ec117828f0dd6175c2ec866707fe13044d2801e809700540768249049e01d40c6403d801a007c1568011002a3d3400380ed0a66269457c818506320cbc14d8f2c801b010c0088f4d000e003c0768005004a00340d9801f0a6625244d284d909b600f409681a300fa150a021c0111e9a001c00780ed000a009400c8063001a06cc00f803d929226940968af91261001e008806100863cb40028f4d000e000c00780ed004a06cc156829905360b4418c803d004e2eac5e38175026500f60d9803d059a08bc5654043802201847a6805901da0cb4097801e801f003c00182770096018400880431e8d012e187831303fd010e002815d09861b7a007c011001e083418683070626012c0238d9900223d1c00280c30022010c6964047808e04ec008800504f21a4c21d800513d63cf2023c005002204ec0234051800a2c747a1404b81da1012007c011001e04ec0028041008f3d0c70980ab06da3d52020c27b003d003e0088f4d000a004405882f5076203b401280470082003c0d78d9900963d144a489a5025a123c006801909063ce2025c005177a2ee46968e090192028c050823504b609847a3807300de114c0cb819505f61bbc1de8416801f02c400883a901da073c18c832f00962bec57b8027134a1a5c4138005001e2dcc7a3404b9262007a020c04116421b62023c0b107620e841338049003d010e1f58ace805b108c25483ca803b0044025400f80863caa002c005001e004401c80bd000a003c01c801100a2012c645801d1e0a37e478b85c51e22044417f81e905b63c5200ec0390022015402583bf1e2e230439681e9016e05f45c480491e2201441f18011009600e451683c71e29003e0028011003e00b4007801d00ca05b40238f0e80cb32ec0578cd2808f05b47d280671f3d0076002801f005a011c23b8065072a372c6688fc900d21bf400e8e9c80d3372c7e48d6309de24f437e872f05a23e0c3ba8a0a80cb011c0f2820500d6104429883951ac63b941208fd31c81011e0088068801f00b400f80050022011c032800f00d3015410284110e523c92007c39500d2372c12f84ef05a201b439781f31ac608f4007805b13ea10a408c808e80db0ab415a853f1f0501a610284110ec23902032c02d000a00440328c94808f00b400f8005002201a464a8c67008e2852034c16d1f4a05b47cf80111e1e019e37684bf1a9a0074743402d803e00140088f191f723ecc10a802d04120b647bb406599a2011c3768c17188207946274013846e07ca002c0051936004c00f4033891e126401940139e9a3d1c0328f3905fe004c18481111e9239947048f4b0b5218cc03382db1e5a03dc113848f09020c8433a864d0cae182a033cf4b09aa00ac07b82ef14863cb2015c02b091101967a580671e8e0f8c03284d51cca03c42794067898601963718f4680af252426d8e6501a63d2a002c0050012015c0328c9d04f631f2032c06500ce3ac40b68eb480cf09ec0ee8f3a80cb019475a82331d6d019613d8693087627a47a740579eaa043c75e4005800a002623b801e800b001400f804d00123d7c09b8f3e809b02bc7a1852f004e19943f684ab141e19d41694009801232840b68f428013180409b852f1c0e1ac41858f2a800b001400f845f02e2)) (q (ReplayFast.packedGroup 5 0x2f400580051e7a0dcc6954001801e00340058005004a00047aa80f7034e001c7a1400180020014007800b03be16bc00183dd07ca3f447a14001801600047374009802200240058e128023003c0068011003d002600f800d0012003c008c13701ee14bc0cf84e11566131c01d81870a86151427e81f5031a0b4c2ed4009801600047378009001a003c0058f5503e20084002809900220f741f28f4300323f42008c00b01a6046c699400f801e002c7a6400f801a002c0008e651c12003c008869d002a3d243628f448023003c006800b000a38240be8011031634b402289551e7217c47a44011800a00040058e651c12003c006814102060414156848f004e3d2424e85f11e8a0be479c400f80163bb40008e651c1200142f28f46801b00440068013000a002c030813b023e003c7a14013801600040098f37004239bc18f801c8027004400580010012004c00d803f002e398a00dc01b0016005c75880951e81005e0058001000a0f945638b1d07b2104421d874900ed004e0058f2f026e3cac1198f30801b005c01180130042002c0008e6f1dee003469a82911c2500860058ebc8027002c0208ea100423ae415a80131fc1008e0058f3700523aba00bc0050016005c79b80211e66008c7958b1d158e17b421d84110e923cba011c00b0ad2094a010c00b000a009c247801f0906013200bc0050016000400b8e55063e39bc7f0803f1cd60d347314017802e0c7c005801d923e3d8200bc31f002e006e09b801e802f001448f829d002e2c744378ac7087610443a48914802f002c7a0401180163cb4005801102fa0c7c0008e65123e3d2a008c00b1e9a004400a8f450002002c73284cf002e123c0198f390d86169a00bc00100162cd4732401580163d3400080051292269427e8f4709ca0fac02b4011801600d2006c00b13ea10a421d8a2908ba3d52005c02f0016004446080bc801700440008e61003a396a003c0af08460934001889f06a210ec6bf802c800300040118007001600141f2800d002e123c24d8015004e3eb200bc1a7000900362418004800f001c0008f390022003200ac3c309362462006c00700023e4479c80391e09001e003800b801600047044007800e002c00c800d086210ac00a8021000201747a240078016003421a84110002001c0be801b002d008607882ed09b200aa00dcd2d04823f4a00bc0011dd9002e00a8001000e004401c800b02f900560008e35000a006c00880011e32084c72482b300623dda006c015001a009c34b8001000e05f41e8801700423bb4005c31d0015008601c8e091a5a1b4c7a44015801a1a5c00083d107960f740028f4d1e32) (ReplayFast.packedGroup 1 0x3e0014007800d000203dc270848f0906003c000800d01ee164409b8009052a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27676 : (runProg 6 (evenMask 217) (s27676,get4 s27676 0) p27676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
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
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h57 h74 h85 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u201 := (R u129 Z3325 129)
  have u202 := (R u201 Z3326 201)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3793 u194 194)
  have u186 := (R Z3842 u194 194)
  have u187 := (R Z3852 u196 196)
  have u53 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57) u177 177)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s27676 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4926,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5544,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1899,(R (R Z6624 u37 37) u123 123),Z1899,Z1899⟩,⟨Z2946,(R (R Z7213 u74 74) u123 123),Z2946,Z2946⟩⟩,⟨⟨Z287,Z5071,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5833,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z6785 u37 37),Z2110,Z2110⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7356 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z478,Z5168,Z478,Z478⟩,⟨(R u32 Z1431 32),(R Z6102 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R (R Z6915 u74 74) u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3733,(R Z7520 u123 123),Z3733,Z3733⟩⟩,⟨⟨Z667,Z5305,Z667,Z667⟩,⟨(R u96 Z1602 96),Z6307,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),Z7072,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4783,(R (R Z7721 u116 116) u123 123),Z4783,Z4783⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4957,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1015,Z5610,Z1015,Z1015⟩,⟨Z1955,(R (R Z6672 u61 61) u116 116),Z1955,Z1955⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7247 u61 61) u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5094,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1283,Z5870,Z1283,Z1283⟩,⟨Z2155,(R (R Z6817 u61 61) u83 83),Z2155,Z2155⟩,⟨Z3399,(R Z7398 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z544,Z5190,Z544,Z544⟩,⟨(R Z1489 u61 61),Z6144,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2328,(R Z6953 u116 116),Z2328,Z2328⟩,⟨Z3859,(R Z7551 u61 61),Z3859,Z3859⟩⟩,⟨⟨Z705,Z5356,Z705,Z705⟩,⟨(R u96 Z1644 96),Z6362,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z7118,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4817,(R Z7766 u123 123),Z4817,Z4817⟩⟩⟩,⟨⟨⟨Z183,Z5014,Z183,Z183⟩,⟨(R u21 Z1101 21),Z5694,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6730 u61 61),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z3101 u123 123),(R (R (R Z7282 u61 61) u74 74) u116 116),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z350,Z5125,Z350,Z350⟩,⟨Z1340,Z5988,Z1340,Z1340⟩,⟨(R Z2188 u74 74),(R Z6860 u37 37),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3510,(R Z7436 u37 37),Z3510,Z3510⟩⟩,⟨⟨Z567,Z5240,Z567,Z567⟩,⟨(R u32 Z1522 32),(R Z6194 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2347,(R Z6990 u123 123),Z2347,Z2347⟩,⟨Z3886,(R (R Z7595 u83 83) u123 123),Z3886,Z3886⟩⟩,⟨⟨Z749,Z5381,Z749,Z749⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6422 u83 83),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2646,(R Z7152 u116 116),Z2646,Z2646⟩,⟨Z4862,(R Z7831 u61 61),Z4862,Z4862⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5046,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1162 21),Z5749,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2050 48),(R (R Z6758 u74 74) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7319 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z383,Z5146,Z383,Z383⟩,⟨Z1381,Z6048,Z1381,Z1381⟩,⟨(R Z2238 u123 123),Z6891,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3652,(R Z7476 u116 116),Z3652,Z3652⟩⟩,⟨⟨Z634,Z5270,Z634,Z634⟩,⟨(R u96 Z1561 96),Z6254,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R (R Z7025 u116 116) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z4757,(R (R (R Z7632 u61 61) u83 83) u123 123),Z4757,Z4757⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5417,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u35 Z1820 35),(R Z6537 u37 37),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u119 (R u115 Z2819 115) 119),(R Z7185 u74 74),(R u119 (R u115 Z2819 115) 119),(R u119 (R u115 Z2819 115) 119)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5566,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6630 u116 116),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2965,(R (R (R Z7219 u37 37) u74 74) u83 83),Z2965,Z2965⟩⟩,⟨⟨Z293,Z5076,Z293,Z293⟩,⟨(R u96 Z1241 96),Z5841,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6796,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7370 u37 37),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5175,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),Z6112,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z6922,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3760,(R Z7525 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z671,Z5312,Z671,Z671⟩,⟨(R u96 Z1606 96),(R Z6320 u37 37),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),(R Z7081 u61 61),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4791,(R Z7741 u37 37),Z4791,Z4791⟩⟩⟩,⟨⟨⟨Z159,Z4981,Z159,Z159⟩,⟨(R (R Z1037 u83 83) u116 116),Z5649,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u118 Z1960 118),(R (R Z6712 u61 61) u123 123),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3018,(R (R Z7255 u74 74) u123 123),Z3018,Z3018⟩⟩,⟨⟨Z329,Z5100,Z329,Z329⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z5923 u37 37),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2164,(R Z6833 u116 116),Z2164,Z2164⟩,⟨Z3436,(R Z7405 u116 116),Z3436,Z3436⟩⟩,⟨⟨Z551,Z5206,Z551,Z551⟩,⟨Z1504,(R Z6162 u123 123),Z1504,Z1504⟩,⟨Z2334,(R Z6960 u83 83),Z2334,Z2334⟩,⟨Z3864,(R (R Z7566 u61 61) u123 123),Z3864,Z3864⟩⟩,⟨⟨(R Z720 u74 74),Z5362,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1648 96),(R Z6379 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),(R Z7126 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4828,(R Z7800 u37 37),Z4828,Z4828⟩⟩⟩,⟨⟨⟨Z187,Z5019,Z187,Z187⟩,⟨(R u118 Z1134 118),Z5704,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u119 Z2017 119),Z6741,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3141,Z7293,Z3141,Z3141⟩⟩,⟨⟨Z354,Z5131,Z354,Z354⟩,⟨(R Z1354 u74 74),(R Z6006 u116 116),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u35 Z2197 35),(R Z6867 u123 123),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3533,(R Z7447 u116 116),Z3533,Z3533⟩⟩,⟨⟨Z591,Z5252,Z591,Z591⟩,⟨(R u32 Z1533 32),(R (R Z6210 u74 74) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z6998,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z4736,(R (R Z7609 u37 37) u83 83),Z4736,Z4736⟩⟩,⟨⟨Z767,Z5395,Z767,Z767⟩,⟨Z1756,(R Z6438 u83 83),Z1756,Z1756⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7161 u116 116) u123 123),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4869,(R (R (R Z7842 u61 61) u116 116) u123 123),Z4869,Z4869⟩⟩⟩,⟨⟨⟨Z262,Z5058,Z262,Z262⟩,⟨Z1201,Z5768,Z1201,Z1201⟩,⟨(R u112 Z2065 112),Z6764,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z3193 118),(R (R Z7326 u83 83) u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z404,Z5150,Z404,Z404⟩,⟨(R Z1407 u83 83),(R Z6070 u37 37),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2242,(R Z6899 u123 123),Z2242,Z2242⟩,⟨Z3672,(R Z7490 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5277,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),(R Z6270 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R Z7039 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z4762,Z7694,Z4762,Z4762⟩⟩,⟨⟨Z883,Z5453,Z883,Z883⟩,⟨(R u35 Z1826 35),(R Z6546 u116 116),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u119 Z2823 119),(R Z7192 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4938,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,Z5581,Z991,Z991⟩,⟨Z1924,(R Z6646 u123 123),Z1924,Z1924⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z7225 u74 74) u83 83) u123 123),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z297,Z5081,Z297,Z297⟩,⟨(R u96 Z1247 96),Z5849,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2139,Z6803,Z2139,Z2139⟩,⟨Z3335,(R (R Z7376 u37 37) u61 61),Z3335,Z3335⟩⟩,⟨⟨Z522,Z5181,Z522,Z522⟩,⟨(R u96 Z1452 96),(R Z6118 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2292,(R Z6930 u123 123),Z2292,Z2292⟩,⟨Z3764,(R Z7539 u37 37),Z3764,Z3764⟩⟩,⟨⟨Z679,Z5336,Z679,Z679⟩,⟨(R u32 Z1629 32),(R Z6328 u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),Z7088,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4798,(R (R Z7747 u37 37) u61 61),Z4798,Z4798⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4992,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z1041 u116 116),Z5659,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u118 Z1967 118),Z6717,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3052,(R (R Z7269 u37 37) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z335,Z5108,Z335,Z335⟩,⟨Z1313,(R Z5962 u74 74),Z1313,Z1313⟩,⟨Z2170,(R Z6840 u37 37),Z2170,Z2170⟩,⟨Z3454,(R Z7413 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z558,Z5217,Z558,Z558⟩,⟨(R Z1513 u85 85),(R Z6170 u74 74),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2339,(R (R Z6965 u83 83) u116 116),Z2339,Z2339⟩,⟨Z3876,(R (R Z7582 u83 83) u116 116),Z3876,Z3876⟩⟩,⟨⟨Z735,Z5372,Z735,Z735⟩,⟨(R u96 Z1652 96),(R Z6396 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),(R Z7131 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4842,(R (R (R Z7806 u37 37) u116 116) u123 123),Z4842,Z4842⟩⟩⟩,⟨⟨⟨Z191,Z5032,Z191,Z191⟩,⟨(R u118 Z1140 118),Z5713,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z2025 u99 99),(R Z6748 u74 74),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R Z3155 u117 117),(R Z7301 u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z366,Z5138,Z366,Z366⟩,⟨Z1360,(R Z6026 u61 61),Z1360,Z1360⟩,⟨Z2205,(R (R Z6873 u61 61) u116 116),Z2205,Z2205⟩,⟨Z3591,(R Z7461 u37 37),Z3591,Z3591⟩⟩,⟨⟨(R Z613 u74 74),Z5260,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1547 96),(R (R Z6228 u74 74) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z7013 u37 37),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z4743,(R Z7615 u83 83),Z4743,Z4743⟩⟩,⟨⟨Z773,Z5402,Z773,Z773⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z6446 u61 61) u83 83),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u118 Z2776 118),(R (R Z7172 u61 61) u123 123),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4883⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5063,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1210 32),Z5776,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z6769,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3235 u55 55) u61 61),Z7343,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u65 Z447 65),Z5155,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6077 u116 116),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u48 Z2253 48),(R Z6903 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3680,(R (R Z7495 u83 83) u116 116),Z3680,Z3680⟩⟩,⟨⟨Z657,Z5292,Z657,Z657⟩,⟨(R u32 Z1578 32),(R Z6286 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),(R (R Z7047 u74 74) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4768,(R (R Z7706 u37 37) u116 116),Z4768,Z4768⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5488,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1857,(R Z6602 u37 37),Z1857,Z1857⟩,⟨(R u119 Z2833 119),(R (R Z7200 u74 74) u123 123),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4942,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z5586,Z999,Z999⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6662 u116 116),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2991,(R Z7241 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z308,Z5087,Z308,Z308⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5859,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2144,(R Z6808 u83 83),Z2144,Z2144⟩,⟨Z3393,(R Z7382 u61 61),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5185,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1466,Z6132,Z1466,Z1466⟩,⟨(R Z2318 u61 61),(R Z6940 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3829,(R (R Z7545 u37 37) u61 61),Z3829,Z3829⟩⟩,⟨⟨Z693,Z5342,Z693,Z693⟩,⟨(R u32 Z1638 32),(R Z6344 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2458 48),(R (R Z7099 u37 37) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4806,(R Z7753 u61 61),Z4806,Z4806⟩⟩⟩,⟨⟨⟨Z174,Z5001,Z174,Z174⟩,⟨(R u53 (R u21 Z1057 21) 53),Z5669,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1972,(R Z6723 u37 37),Z1972,Z1972⟩,⟨Z3078,(R (R Z7276 u74 74) u123 123),Z3078,Z3078⟩⟩,⟨⟨Z346,Z5116,Z346,Z346⟩,⟨Z1327,Z5970,Z1327,Z1327⟩,⟨(R Z2184 u74 74),(R Z6846 u123 123),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3462,(R Z7420 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z562,Z5228,Z562,Z562⟩,⟨(R Z1517 u85 85),(R Z6180 u74 74),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2343,(R Z6984 u37 37),Z2343,Z2343⟩,⟨Z3880,(R (R Z7589 u37 37) u83 83),Z3880,Z3880⟩⟩,⟨⟨Z739,Z5377,Z739,Z739⟩,⟨(R u96 Z1656 96),(R (R Z6417 u37 37) u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),(R (R Z7146 u37 37) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4854,(R (R (R Z7817 u37 37) u61 61) u123 123),Z4854,Z4854⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5040,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1149 21),Z5743,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2039 48),(R Z6753 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3177,Z7310,Z3177,Z3177⟩⟩,⟨⟨Z378,Z5142,Z378,Z378⟩,⟨Z1375,Z6038,Z1375,Z1375⟩,⟨Z2219,Z6885,Z2219,Z2219⟩,⟨Z3617,(R (R Z7467 u37 37) u61 61),Z3617,Z3617⟩⟩,⟨⟨Z618,Z5265,Z618,Z618⟩,⟨(R u96 Z1557 96),(R Z6242 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z7019,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z4751,(R (R (R Z7621 u83 83) u116 116) u123 123),Z4751,Z4751⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5407,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6524,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7178 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z4892⟩⟩,⟨⟨⟨Z277,Z5067,Z277,Z277⟩,⟨(R u32 Z1218 32),Z5787,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,(R Z6777 u123 123),Z2084,Z2084⟩,⟨(R Z3260 u123 123),Z7350,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z455 u74 74),Z5160,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u32 Z1419 32),Z6090,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),(R (R Z6909 u37 37) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3710,Z7512,Z3710,Z3710⟩⟩,⟨⟨Z663,Z5301,Z663,Z663⟩,⟨(R u32 Z1582 32),Z6294,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),Z7057,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z4775,(R Z7712 u116 116),Z4775,Z4775⟩⟩,⟨⟨Z926,Z5526,Z926,Z926⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z6608 u37 37) u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2865 u55 55),(R (R Z7207 u37 37) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4927,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5547,Z941,Z941⟩,⟨Z1901,(R (R Z6626 u37 37) u61 61),Z1901,Z1901⟩,⟨Z2958,(R (R Z7214 u61 61) u74 74),Z2958,Z2958⟩⟩,⟨⟨Z289,Z5072,Z289,Z289⟩,⟨(R u96 Z1235 96),Z5834,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2113,(R Z6787 u116 116),Z2113,Z2113⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7359,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5172,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),Z6106,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R (R Z6916 u61 61) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3735,(R Z7521 u61 61),Z3735,Z3735⟩⟩,⟨⟨Z668,Z5306,Z668,Z668⟩,⟨(R u96 Z1603 96),Z6310,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),Z7075,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4785,(R (R Z7722 u61 61) u116 116),Z4785,Z4785⟩⟩⟩,⟨⟨⟨(R (R Z139 u83 83) u99 99),Z4960,(R (R Z139 u83 83) u99 99),(R (R Z139 u83 83) u99 99)⟩,⟨Z1027,Z5635,Z1027,Z1027⟩,⟨(R u118 Z1956 118),(R Z6702 u123 123),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3005,(R (R Z7249 u37 37) u74 74),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5095,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1286,Z5871,Z1286,Z1286⟩,⟨Z2156,Z6829,Z2156,Z2156⟩,⟨Z3432,Z7401,Z3432,Z3432⟩⟩,⟨⟨Z545,Z5196,Z545,Z545⟩,⟨Z1498,(R Z6146 u116 116),Z1498,Z1498⟩,⟨Z2329,Z6956,Z2329,Z2329⟩,⟨Z3860,(R (R Z7555 u116 116) u123 123),Z3860,Z3860⟩⟩,⟨⟨Z706,Z5357,Z706,Z706⟩,⟨(R u96 Z1645 96),(R Z6370 u37 37),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R Z7120 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4818,(R Z7767 u61 61),Z4818,Z4818⟩⟩⟩,⟨⟨⟨Z184,Z5015,Z184,Z184⟩,⟨(R u21 Z1103 21),Z5695,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u119 Z2006 119),Z6734,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R Z7290 u74 74) u123 123),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨Z351,Z5126,Z351,Z351⟩,⟨Z1342,Z5990,Z1342,Z1342⟩,⟨Z2189,(R (R Z6861 u37 37) u123 123),Z2189,Z2189⟩,⟨Z3512,Z7437,Z3512,Z3512⟩⟩,⟨⟨Z569,Z5247,Z569,Z569⟩,⟨(R u32 Z1523 32),(R (R Z6202 u37 37) u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R Z6993 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z4733,(R (R Z7596 u61 61) u83 83),Z4733,Z4733⟩⟩,⟨⟨Z761,Z5390,Z761,Z761⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6424 u83 83),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2647,(R Z7156 u123 123),Z2647,Z2647⟩,⟨Z4863,(R (R Z7832 u61 61) u123 123),Z4863,Z4863⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5052,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u119 Z1184 119),Z5751,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),(R Z6761 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3184 u54 54),(R Z7322 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z392,Z5147,Z392,Z392⟩,⟨Z1385,(R Z6050 u83 83),Z1385,Z1385⟩,⟨(R (R Z2239 u99 99) u123 123),Z6894,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3654,(R (R Z7477 u116 116) u123 123),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5271,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1570,(R Z6262 u37 37),Z1570,Z1570⟩,⟨(R u112 Z2387 112),(R (R Z7026 u61 61) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z4758,(R Z7689 u37 37),Z4758,Z4758⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5422,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u35 Z1821 35),(R Z6538 u37 37),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u119 (R u115 Z2820 115) 119),(R (R Z7186 u74 74) u123 123),(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4932,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5574,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6631 u116 116),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7220 u74 74) u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z294,Z5077,Z294,Z294⟩,⟨(R u96 Z1242 96),Z5842,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6798 u37 37),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7371 u37 37) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z512,Z5176,Z512,Z512⟩,⟨(R u96 Z1446 96),Z6113,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z6924 u37 37),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3761,Z7528,Z3761,Z3761⟩⟩,⟨⟨Z676,Z5328,Z676,Z676⟩,⟨(R u96 Z1607 96),Z6322,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R Z7082 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4792,(R (R Z7742 u37 37) u116 116),Z4792,Z4792⟩⟩⟩,⟨⟨⟨Z160,Z4984,Z160,Z160⟩,⟨(R (R Z1038 u83 83) u116 116),Z5651,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u118 Z1962 118),Z6713,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7256 u61 61) u74 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z332,Z5105,Z332,Z332⟩,⟨(R (R Z1306 u81 81) u121 121),Z5954,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2165,Z6836,Z2165,Z2165⟩,⟨Z3437,Z7408,Z3437,Z3437⟩⟩,⟨⟨Z555,Z5207,Z555,Z555⟩,⟨Z1505,(R Z6164 u123 123),Z1505,Z1505⟩,⟨Z2335,(R Z6961 u83 83),Z2335,Z2335⟩,⟨Z3873,(R Z7578 u83 83),Z3873,Z3873⟩⟩,⟨⟨Z721,Z5363,Z721,Z721⟩,⟨(R u96 Z1649 96),(R Z6380 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),(R Z7127 u61 61),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4831,(R (R Z7801 u37 37) u123 123),Z4831,Z4831⟩⟩⟩,⟨⟨⟨Z188,Z5023,Z188,Z188⟩,⟨(R u118 Z1137 118),Z5706,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2018,(R Z6742 u116 116),Z2018,Z2018⟩,⟨Z3147,Z7296,Z3147,Z3147⟩⟩,⟨⟨Z356,Z5132,Z356,Z356⟩,⟨Z1355,(R Z6008 u116 116),Z1355,Z1355⟩,⟨(R u35 Z2200 35),(R Z6868 u61 61),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3572,Z7450,Z3572,Z3572⟩⟩,⟨⟨Z599,Z5256,Z599,Z599⟩,⟨(R u32 Z1534 32),(R (R Z6212 u74 74) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R Z6999 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z4737,(R (R (R Z7610 u37 37) u83 83) u123 123),Z4737,Z4737⟩⟩,⟨⟨Z768,Z5396,Z768,Z768⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6440 u83 83),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7162 u61 61) u116 116),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4870,(R (R Z7852 u61 61) u123 123),Z4870,Z4870⟩⟩⟩,⟨⟨⟨Z263,Z5060,Z263,Z263⟩,⟨(R u32 Z1203 32),Z5770,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z6765,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z3202 118),(R Z7329 u83 83),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z405,Z5151,Z405,Z405⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z6072 u37 37),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u48 Z2243 48),(R Z6900 u61 61),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3675,(R Z7491 u83 83),Z3675,Z3675⟩⟩,⟨⟨Z645,Z5279,Z645,Z645⟩,⟨(R u32 Z1575 32),(R Z6272 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z7043 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4763,(R Z7695 u123 123),Z4763,Z4763⟩⟩,⟨⟨Z894,Z5459,Z894,Z894⟩,⟨(R u35 Z1828 35),Z6560,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u119 (R u115 Z2830 115) 119),(R (R Z7194 u37 37) u74 74),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4939,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,Z5582,Z992,Z992⟩,⟨Z1937,(R Z6648 u123 123),Z1937,Z1937⟩,⟨Z2984,(R (R (R Z7226 u61 61) u74 74) u83 83),Z2984,Z2984⟩⟩,⟨⟨Z298,Z5082,Z298,Z298⟩,⟨Z1250,Z5851,Z1250,Z1250⟩,⟨Z2140,(R Z6804 u123 123),Z2140,Z2140⟩,⟨Z3337,(R Z7377 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z531,Z5182,Z531,Z531⟩,⟨(R u96 Z1456 96),(R Z6120 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,⟨Z3826,(R (R Z7540 u37 37) u116 116),Z3826,Z3826⟩⟩,⟨⟨Z680,Z5337,Z680,Z680⟩,⟨(R u32 Z1632 32),Z6338,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2453,(R Z7089 u116 116),Z2453,Z2453⟩,⟨Z4799,(R Z7748 u116 116),Z4799,Z4799⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4994,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u21 Z1044 21),Z5660,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1968,(R Z6718 u83 83),Z1968,Z1968⟩,⟨Z3054,(R (R (R Z7270 u37 37) u74 74) u123 123),Z3054,Z3054⟩⟩,⟨⟨Z340,Z5109,Z340,Z340⟩,⟨Z1315,(R Z5964 u74 74),Z1315,Z1315⟩,⟨Z2176,Z6841,Z2176,Z2176⟩,⟨Z3455,(R (R Z7415 u37 37) u83 83),Z3455,Z3455⟩⟩,⟨⟨Z559,Z5221,Z559,Z559⟩,⟨(R Z1514 u85 85),(R Z6174 u74 74),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2340,(R (R Z6969 u83 83) u123 123),Z2340,Z2340⟩,⟨Z3877,(R Z7585 u83 83),Z3877,Z3877⟩⟩,⟨⟨Z736,Z5374,Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z6406 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),(R Z7135 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4843,(R (R (R Z7807 u37 37) u61 61) u116 116),Z4843,Z4843⟩⟩⟩,⟨⟨⟨Z192,Z5036,Z192,Z192⟩,⟨(R u118 Z1141 118),Z5720,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2032 48),(R Z6749 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7305 u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z374,Z5139,Z374,Z374⟩,⟨Z1369,Z6030,Z1369,Z1369⟩,⟨Z2208,(R Z6882 u61 61),Z2208,Z2208⟩,⟨Z3614,(R (R Z7462 u37 37) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z614 u74 74),Z5261,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1548 96),(R (R Z6230 u61 61) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R (R Z7014 u37 37) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z4744,(R (R Z7616 u83 83) u123 123),Z4744,Z4744⟩⟩,⟨⟨Z774,Z5404,Z774,Z774⟩,⟨(R u35 Z1770 35),(R (R Z6448 u61 61) u83 83),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u118 Z2780 118),(R Z7173 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4885⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5064,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1212 32),Z5777,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R Z6771 u37 37),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3236 u55 55),(R Z7345 u37 37),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u65 Z449 65),Z5156,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1412 u83 83) u123 123),(R Z6078 u116 116),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u48 Z2254 48),(R (R Z6904 u74 74) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3684,(R Z7498 u83 83),Z3684,Z3684⟩⟩,⟨⟨Z658,Z5293,Z658,Z658⟩,⟨(R u32 Z1579 32),(R Z6288 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),(R (R Z7051 u74 74) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z4769,(R Z7709 u37 37),Z4769,Z4769⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5497,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1859,(R (R Z6605 u37 37) u116 116),Z1859,Z1859⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7201 u61 61) u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z4914⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4944,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1005,Z5597,Z1005,Z1005⟩,⟨(R Z1950 u54 54),(R Z6664 u116 116),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7242 u74 74) u116 116),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z309,Z5088,Z309,Z309⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5861,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2145,(R (R Z6810 u37 37) u83 83),Z2145,Z2145⟩,⟨Z3394,(R (R Z7386 u116 116) u123 123),Z3394,Z3394⟩⟩,⟨⟨Z539,Z5186,Z539,Z539⟩,⟨Z1478,(R Z6138 u37 37),Z1478,Z1478⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z6944 u123 123),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3830,(R Z7546 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z694,Z5345,Z694,Z694⟩,⟨(R u32 Z1640 32),(R Z6346 u61 61),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2462 48),(R Z7100 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4807,(R Z7756 u116 116),Z4807,Z4807⟩⟩⟩,⟨⟨⟨Z177,Z5002,Z177,Z177⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5671,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1977,Z6724,Z1977,Z1977⟩,⟨Z3094,(R (R Z7277 u61 61) u74 74),Z3094,Z3094⟩⟩,⟨⟨Z347,Z5120,Z347,Z347⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨(R Z2185 u74 74),(R Z6847 u61 61),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3463,(R (R Z7421 u83 83) u123 123),Z3463,Z3463⟩⟩,⟨⟨Z563,Z5229,Z563,Z563⟩,⟨(R Z1518 u85 85),(R (R Z6182 u74 74) u83 83),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2344,Z6985,Z2344,Z2344⟩,⟨Z3881,(R Z7590 u83 83),Z3881,Z3881⟩⟩,⟨⟨Z740,Z5378,Z740,Z740⟩,⟨(R u96 Z1657 96),(R (R Z6418 u37 37) u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),(R Z7149 u37 37),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4859,(R (R Z7821 u116 116) u123 123),Z4859,Z4859⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5041,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1151 21),Z5744,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2045 48),(R Z6754 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7312 u37 37),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z379,Z5143,Z379,Z379⟩,⟨Z1376,Z6040,Z1376,Z1376⟩,⟨Z2228,Z6886,Z2228,Z2228⟩,⟨Z3618,(R Z7468 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z621,Z5266,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z6244 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R Z7020 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z4752,(R (R (R Z7622 u61 61) u83 83) u116 116),Z4752,Z4752⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5413,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R Z6528 u123 123),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7180 u37 37) u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z4899⟩⟩,⟨⟨⟨Z283,Z5068,Z283,Z283⟩,⟨(R u32 Z1219 32),Z5800,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6778 u61 61),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3264,(R Z7351 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z471,Z5163,Z471,Z471⟩,⟨(R u32 Z1420 32),Z6092,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),(R Z6910 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3713,(R Z7514 u37 37),Z3713,Z3713⟩⟩,⟨⟨Z664,Z5302,Z664,Z664⟩,⟨(R u96 Z1599 96),(R Z6298 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),Z7058,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z4777,Z7715,Z4777,Z4777⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5529,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6618 u37 37),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2866 u54 54),(R Z7208 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4929,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5548,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1906,(R (R Z6628 u37 37) u61 61),Z1906,Z1906⟩,⟨Z2959,(R (R Z7216 u74 74) u83 83),Z2959,Z2959⟩⟩,⟨⟨Z291,Z5073,Z291,Z291⟩,⟨(R u96 Z1236 96),Z5839,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2116,(R Z6791 u123 123),Z2116,Z2116⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7360 u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5173,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),Z6108,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),Z6917,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3758,(R Z7523 u37 37),Z3758,Z3758⟩⟩,⟨⟨Z669,Z5309,Z669,Z669⟩,⟨(R u96 Z1604 96),Z6312,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),(R Z7076 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4788,(R Z7731 u61 61),Z4788,Z4788⟩⟩⟩,⟨⟨⟨Z141,Z4969,Z141,Z141⟩,⟨Z1029,Z5636,Z1029,Z1029⟩,⟨Z1957,(R Z6708 u61 61),Z1957,Z1957⟩,⟨Z3006,(R (R Z7251 u74 74) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5096,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5879,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2159,(R Z6831 u37 37),Z2159,Z2159⟩,⟨Z3433,(R Z7403 u37 37),Z3433,Z3433⟩⟩,⟨⟨Z548,Z5198,Z548,Z548⟩,⟨Z1499,(R Z6148 u116 116),Z1499,Z1499⟩,⟨Z2332,(R Z6957 u123 123),Z2332,Z2332⟩,⟨Z3861,(R (R Z7556 u61 61) u116 116),Z3861,Z3861⟩⟩,⟨⟨(R Z718 u74 74),Z5359,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6372 u37 37),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),Z7121,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4819,(R (R Z7768 u61 61) u123 123),Z4819,Z4819⟩⟩⟩,⟨⟨⟨Z185,Z5016,Z185,Z185⟩,⟨(R Z1121 u54 54),Z5697,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2007,(R Z6735 u83 83),Z2007,Z2007⟩,⟨Z3134,(R (R Z7291 u61 61) u74 74),Z3134,Z3134⟩⟩,⟨⟨Z352,Z5127,Z352,Z352⟩,⟨Z1348,(R Z5998 u37 37),Z1348,Z1348⟩,⟨(R u35 Z2191 35),(R (R Z6862 u37 37) u61 61),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3515,(R Z7445 u37 37),Z3515,Z3515⟩⟩,⟨⟨Z588,Z5248,Z588,Z588⟩,⟨(R u32 Z1531 32),(R (R Z6204 u37 37) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z6994,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z4734,(R (R Z7605 u37 37) u83 83),Z4734,Z4734⟩⟩,⟨⟨Z762,Z5391,Z762,Z762⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6426 u83 83) u116 116),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2648,(R Z7157 u61 61),Z2648,Z2648⟩,⟨Z4864,(R (R Z7840 u116 116) u123 123),Z4864,Z4864⟩⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨(R u119 Z1194 119),Z5761,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2061 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z3189 118),(R (R Z7324 u37 37) u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z401,Z5148,Z401,Z401⟩,⟨Z1389,Z6058,Z1389,Z1389⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6895 u116 116),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3656,(R (R Z7478 u61 61) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5272,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1572,Z6266,Z1572,Z1572⟩,⟨(R u112 Z2388 112),(R (R Z7036 u61 61) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z4760,Z7690,Z4760,Z4760⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5425,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u35 Z1822 35),(R Z6540 u37 37),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u119 Z2821 119),(R (R Z7187 u61 61) u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4935,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z989,Z5576,Z989,Z989⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6632 u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z7221 u74 74) u83 83) u116 116),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z295,Z5078,Z295,Z295⟩,⟨(R u96 Z1244 96),Z5843,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6799,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3331,(R Z7374 u37 37),Z3331,Z3331⟩⟩,⟨⟨Z518,Z5177,Z518,Z518⟩,⟨(R u96 Z1450 96),Z6114,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),Z6925,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3762,(R Z7529 u123 123),Z3762,Z3762⟩⟩,⟨⟨Z677,Z5330,Z677,Z677⟩,⟨(R u96 Z1608 96),Z6324,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),Z7085,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4793,(R Z7745 u37 37),Z4793,Z4793⟩⟩⟩,⟨⟨⟨Z161,Z4988,Z161,Z161⟩,⟨(R (R Z1039 u83 83) u116 116),Z5657,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1963,Z6715,Z1963,Z1963⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7265 u37 37) u74 74),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z333,Z5106,Z333,Z333⟩,⟨Z1307,Z5956,Z1307,Z1307⟩,⟨Z2167,(R Z6837 u123 123),Z2167,Z2167⟩,⟨Z3439,(R Z7409 u123 123),Z3439,Z3439⟩⟩,⟨⟨Z556,Z5211,Z556,Z556⟩,⟨Z1508,(R Z6166 u61 61),Z1508,Z1508⟩,⟨Z2337,(R (R Z6963 u37 37) u83 83),Z2337,Z2337⟩,⟨Z3874,(R (R Z7580 u37 37) u83 83),Z3874,Z3874⟩⟩,⟨⟨(R Z723 u74 74),Z5366,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),Z6392,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),(R Z7129 u37 37),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4837,(R (R Z7802 u37 37) u61 61),Z4837,Z4837⟩⟩⟩,⟨⟨⟨Z189,Z5029,Z189,Z189⟩,⟨Z1138,Z5707,Z1138,Z1138⟩,⟨(R u119 Z2019 119),(R Z6746 u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7297,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z357,Z5133,Z357,Z357⟩,⟨(R Z1356 u74 74),Z6020,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u35 Z2203 35),(R Z6871 u116 116),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3579,(R Z7451 u123 123),Z3579,Z3579⟩⟩,⟨⟨Z600,Z5258,Z600,Z600⟩,⟨(R u32 Z1535 32),(R Z6224 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z7000 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z4741,(R (R (R Z7611 u37 37) u61 61) u83 83),Z4741,Z4741⟩⟩,⟨⟨Z771,Z5397,Z771,Z771⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6442 u83 83) u123 123),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u118 Z2774 118),(R Z7170 u123 123),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4876⟩⟩,⟨⟨⟨Z267,Z5061,Z267,Z267⟩,⟨(R u32 Z1206 32),Z5772,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R Z6766 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3207,(R (R Z7330 u83 83) u123 123),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z443 65),Z5152,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1409 u123 123),Z6074,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u48 Z2247 48),(R Z6901 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3677,(R (R Z7493 u37 37) u83 83),Z3677,Z3677⟩⟩,⟨⟨Z651,Z5280,Z651,Z651⟩,⟨(R u32 Z1576 32),Z6282,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R (R Z7045 u37 37) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4764,(R Z7696 u61 61),Z4764,Z4764⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5464,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1834,(R Z6562 u123 123),Z1834,Z1834⟩,⟨(R u119 (R u115 Z2831 115) 119),(R Z7195 u74 74),(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4940,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z5583,Z993,Z993⟩,⟨Z1942,(R Z6650 u61 61),Z1942,Z1942⟩,⟨Z2985,(R Z7238 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z299,Z5083,Z299,Z299⟩,⟨Z1254,Z5857,Z1254,Z1254⟩,⟨Z2141,(R Z6805 u61 61),Z2141,Z2141⟩,⟨Z3339,Z7380,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5183,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z6126,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2302,Z6936,Z2302,Z2302⟩,⟨Z3827,(R Z7543 u37 37),Z3827,Z3827⟩⟩,⟨⟨Z688,Z5338,Z688,Z688⟩,⟨(R u32 Z1633 32),Z6340,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),(R Z7093 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4803,Z7751,Z4803,Z4803⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4995,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u53 (R u21 Z1046 21) 53),Z5666,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u118 Z1969 118),Z6720,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3075,(R (R (R Z7271 u37 37) u61 61) u74 74),Z3075,Z3075⟩⟩,⟨⟨Z342,Z5110,Z342,Z342⟩,⟨Z1316,Z5966,Z1316,Z1316⟩,⟨Z2179,(R Z6842 u116 116),Z2179,Z2179⟩,⟨Z3456,(R Z7416 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z560,Z5224,Z560,Z560⟩,⟨Z1515,(R Z6176 u74 74),Z1515,Z1515⟩,⟨Z2341,(R (R Z6970 u61 61) u83 83),Z2341,Z2341⟩,⟨Z3878,(R (R Z7586 u83 83) u123 123),Z3878,Z3878⟩⟩,⟨⟨Z737,Z5375,Z737,Z737⟩,⟨(R u96 Z1654 96),(R Z6408 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),(R Z7136 u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4848,(R (R Z7815 u37 37) u123 123),Z4848,Z4848⟩⟩⟩,⟨⟨⟨Z193,Z5038,Z193,Z193⟩,⟨(R Z1142 u85 85),Z5727,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6750 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7307 u83 83),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z375,Z5140,Z375,Z375⟩,⟨Z1371,(R Z6034 u74 74),Z1371,Z1371⟩,⟨(R u35 Z2209 35),(R (R Z6883 u61 61) u123 123),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3615,(R Z7465 u37 37),Z3615,Z3615⟩⟩,⟨⟨Z616,Z5263,Z616,Z616⟩,⟨(R u96 Z1549 96),Z6234,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z7015 u37 37) u61 61),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z4745,(R (R Z7617 u61 61) u83 83),Z4745,Z4745⟩⟩,⟨⟨Z775,Z5405,Z775,Z775⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R Z6502 u37 37),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7175 u74 74) u83 83),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z4887⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5065,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1215 32),Z5784,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z6772,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z3251 119),Z7346,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u65 Z450 65),Z5157,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R Z6079 u116 116),Z1413,Z1413⟩,⟨(R u48 Z2255 48),(R Z6906 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3707,(R (R Z7499 u83 83) u123 123),Z3707,Z3707⟩⟩,⟨⟨Z659,Z5294,Z659,Z659⟩,⟨(R u32 Z1580 32),(R Z6290 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R (R Z7052 u61 61) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z4773,(R (R Z7710 u37 37) u123 123),Z4773,Z4773⟩⟩,⟨⟨Z920,Z5505,Z920,Z920⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z6606 u37 37) u116 116),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2840,(R (R Z7202 u74 74) u83 83),Z2840,Z2840⟩,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4946,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z5601,Z1008,Z1008⟩,⟨Z1951,(R (R Z6668 u116 116) u123 123),Z1951,Z1951⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7245 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z310,Z5091,Z310,Z310⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5862,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2146,(R Z6811 u83 83),Z2146,Z2146⟩,⟨Z3395,(R (R Z7387 u61 61) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z541,Z5188,Z541,Z541⟩,⟨(R u21 Z1480 21),(R Z6140 u37 37),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2326,Z6948,Z2326,Z2326⟩,⟨Z3831,Z7549,Z3831,Z3831⟩⟩,⟨⟨Z695,Z5352,Z695,Z695⟩,⟨(R u32 Z1642 32),(R Z6348 u61 61),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2465 48),(R (R Z7101 u83 83) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z4812,(R (R Z7757 u116 116) u123 123),Z4812,Z4812⟩⟩⟩,⟨⟨⟨Z181,Z5007,Z181,Z181⟩,⟨Z1095,Z5687,Z1095,Z1095⟩,⟨(R u35 Z1984 35),(R Z6725 u116 116),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R Z3099 u116 116) u123 123),(R (R Z7280 u74 74) u116 116),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩⟩,⟨⟨Z348,Z5122,Z348,Z348⟩,⟨Z1337,(R Z5978 u83 83),Z1337,Z1337⟩,⟨(R Z2186 u74 74),(R Z6856 u37 37),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3464,(R (R Z7422 u61 61) u83 83),Z3464,Z3464⟩⟩,⟨⟨Z564,Z5230,Z564,Z564⟩,⟨(R u32 Z1520 32),(R (R Z6184 u74 74) u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,(R Z6986 u116 116),Z2345,Z2345⟩,⟨Z3884,(R (R Z7591 u83 83) u116 116),Z3884,Z3884⟩⟩,⟨⟨Z745,Z5379,Z745,Z745⟩,⟨(R u96 Z1658 96),(R (R Z6419 u37 37) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),(R (R Z7150 u37 37) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4860,(R (R Z7822 u61 61) u116 116),Z4860,Z4860⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5043,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1159 21),Z5745,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2047 48),(R (R Z6756 u37 37) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7313,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z380,Z5144,Z380,Z380⟩,⟨Z1378,Z6042,Z1378,Z1378⟩,⟨(R (R Z2236 u99 99) u123 123),Z6887,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3619,(R Z7472 u123 123),Z3619,Z3619⟩⟩,⟨⟨Z622,Z5267,Z622,Z622⟩,⟨(R u96 Z1559 96),Z6250,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z7021 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z4753,(R (R Z7630 u83 83) u123 123),Z4753,Z4753⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5414,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z6530 u61 61),Z1818,Z1818⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7181 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z4900⟩⟩,⟨⟨⟨Z284,Z5069,Z284,Z284⟩,⟨(R u32 Z1221 32),Z5817,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6780 u83 83),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7354 u37 37),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z472,Z5166,Z472,Z472⟩,⟨(R u32 Z1426 32),(R Z6094 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R (R Z6911 u74 74) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3719,Z7515,Z3719,Z3719⟩⟩,⟨⟨Z665,Z5303,Z665,Z665⟩,⟨(R u96 Z1600 96),(R Z6300 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),Z7061,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4778,(R Z7717 u61 61),Z4778,Z4778⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5537,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6620 u37 37),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R (R Z7209 u74 74) u116 116),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4930,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5559,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1912,(R Z6629 u116 116),Z1912,Z1912⟩,⟨Z2962,(R (R Z7217 u74 74) u83 83),Z2962,Z2962⟩⟩,⟨⟨Z292,Z5075,Z292,Z292⟩,⟨(R u96 Z1238 96),Z5840,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6795,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7361 u61 61),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5174,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1444 96),Z6110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z6921,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3759,Z7524,Z3759,Z3759⟩⟩,⟨⟨Z670,Z5311,Z670,Z670⟩,⟨(R u96 Z1605 96),(R Z6318 u37 37),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),(R Z7080 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4789,(R (R Z7732 u61 61) u123 123),Z4789,Z4789⟩⟩⟩,⟨⟨⟨Z158,Z4971,Z158,Z158⟩,⟨(R Z1036 u83 83),Z5637,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u118 Z1958 118),(R (R Z6710 u61 61) u123 123),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3009,(R Z7254 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5097,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5883,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2162,Z6832,Z2162,Z2162⟩,⟨Z3434,Z7404,Z3434,Z3434⟩⟩,⟨⟨Z550,Z5202,Z550,Z550⟩,⟨Z1502,Z6158,Z1502,Z1502⟩,⟨Z2333,(R Z6958 u61 61),Z2333,Z2333⟩,⟨Z3862,(R Z7564 u123 123),Z3862,Z3862⟩⟩,⟨⟨(R Z719 u74 74),Z5360,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1647 96),(R Z6378 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),(R Z7122 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4820,(R (R Z7797 u37 37) u116 116),Z4820,Z4820⟩⟩⟩,⟨⟨⟨Z186,Z5017,Z186,Z186⟩,⟨Z1133,Z5702,Z1133,Z1133⟩,⟨(R u119 Z2013 119),Z6737,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3135,(R (R (R Z7292 u61 61) u74 74) u123 123),Z3135,Z3135⟩⟩,⟨⟨Z353,Z5128,Z353,Z353⟩,⟨Z1351,Z6004,Z1351,Z1351⟩,⟨Z2193,(R Z6863 u116 116),Z2193,Z2193⟩,⟨Z3528,Z7446,Z3528,Z3528⟩⟩,⟨⟨Z590,Z5250,Z590,Z590⟩,⟨(R u32 Z1532 32),(R Z6206 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z6995 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z4735,(R (R (R Z7606 u37 37) u83 83) u116 116),Z4735,Z4735⟩⟩,⟨⟨Z764,Z5393,Z764,Z764⟩,⟨Z1749,(R (R Z6428 u83 83) u116 116),Z1749,Z1749⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7160 u116 116),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4868,(R (R Z7841 u61 61) u116 116),Z4868,Z4868⟩⟩⟩,⟨⟨⟨Z261,Z5057,Z261,Z261⟩,⟨(R (R Z1195 u83 83) u85 85),Z5764,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z6763 u61 61) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z3192 118),(R Z7325 u83 83),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z403,Z5149,Z403,Z403⟩,⟨Z1398,Z6062,Z1398,Z1398⟩,⟨(R (R Z2241 u99 99) u123 123),Z6898,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3658,(R Z7487 u61 61),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5273,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),Z6268,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R Z7037 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z4761,(R Z7691 u116 116),Z4761,Z4761⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5430,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u35 Z1824 35),Z6542,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u119 Z2822 119),(R Z7188 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4936,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,Z5577,Z990,Z990⟩,⟨(R (R Z1923 u97 97) u117 117),Z6644,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7224 u74 74) u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z296,Z5080,Z296,Z296⟩,⟨(R u96 Z1245 96),Z5848,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z6800 u116 116),Z2136,Z2136⟩,⟨Z3333,(R (R Z7375 u37 37) u123 123),Z3333,Z3333⟩⟩,⟨⟨Z519,Z5179,Z519,Z519⟩,⟨(R u96 Z1451 96),Z6115,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z6926 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3763,(R Z7530 u61 61),Z3763,Z3763⟩⟩,⟨⟨Z678,Z5333,Z678,Z678⟩,⟨Z1624,(R Z6326 u116 116),Z1624,Z1624⟩,⟨(R u112 Z2436 112),(R Z7087 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4797,(R (R Z7746 u37 37) u123 123),Z4797,Z4797⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4989,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1040 u83 83) u116 116),Z5658,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u118 Z1966 118),Z6716,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z7266 u37 37) u74 74) u116 116),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z334,Z5107,Z334,Z334⟩,⟨Z1310,Z5958,Z1310,Z1310⟩,⟨Z2168,(R Z6838 u61 61),Z2168,Z2168⟩,⟨Z3452,(R Z7412 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z557,Z5213,Z557,Z557⟩,⟨Z1511,(R Z6168 u61 61),Z1511,Z1511⟩,⟨Z2338,(R Z6964 u83 83),Z2338,Z2338⟩,⟨Z3875,(R Z7581 u83 83),Z3875,Z3875⟩⟩,⟨⟨Z724,Z5368,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z6394 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z7130,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4839,(R (R Z7805 u37 37) u116 116),Z4839,Z4839⟩⟩⟩,⟨⟨⟨Z190,Z5030,Z190,Z190⟩,⟨(R u118 Z1139 118),Z5712,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2023 119),(R Z6747 u61 61),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7300,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z359,Z5137,Z359,Z359⟩,⟨(R Z1359 u74 74),(R Z6024 u123 123),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u35 Z2204 35),(R (R Z6872 u116 116) u123 123),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3589,(R Z7452 u61 61),Z3589,Z3589⟩⟩,⟨⟨(R Z612 u74 74),Z5259,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1546 96),(R (R Z6226 u74 74) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R Z7010 u37 37) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z4742,(R (R Z7612 u83 83) u116 116),Z4742,Z4742⟩⟩,⟨⟨Z772,Z5401,Z772,Z772⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6444 u83 83) u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u118 Z2775 118),(R Z7171 u61 61),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4877⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5062,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z5775,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z6768,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3211,(R (R Z7331 u61 61) u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),Z5153,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1410 u83 83) u123 123),Z6076,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u48 Z2248 48),(R Z6902 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3679,(R Z7494 u83 83),Z3679,Z3679⟩⟩,⟨⟨Z654,Z5285,Z654,Z654⟩,⟨(R u32 Z1577 32),Z6284,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),(R Z7046 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4766,(R Z7705 u37 37),Z4766,Z4766⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5473,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1844,(R Z6566 u61 61),Z1844,Z1844⟩,⟨(R u119 (R u115 Z2832 115) 119),(R (R Z7196 u74 74) u116 116),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4941,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z5585,Z996,Z996⟩,⟨(R (R Z1945 u37 37) u54 54),(R Z6652 u61 61),(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2988,(R (R Z7240 u37 37) u74 74),Z2988,Z2988⟩⟩,⟨⟨Z300,Z5086,Z300,Z300⟩,⟨Z1255,Z5858,Z1255,Z1255⟩,⟨Z2143,(R Z6807 u83 83),Z2143,Z2143⟩,⟨Z3341,(R Z7381 u123 123),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5184,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),Z6130,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2308,Z6939,Z2308,Z2308⟩,⟨Z3828,(R (R Z7544 u37 37) u123 123),Z3828,Z3828⟩⟩,⟨⟨Z689,Z5339,Z689,Z689⟩,⟨(R u32 Z1636 32),(R Z6342 u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2457 48),(R Z7094 u61 61),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4805,(R Z7752 u123 123),Z4805,Z4805⟩⟩⟩,⟨⟨⟨Z173,Z5000,Z173,Z173⟩,⟨(R u53 (R u21 Z1051 21) 53),Z5668,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R u118 Z1970 118),Z6721,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3077,(R (R Z7272 u74 74) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z344,Z5114,Z344,Z344⟩,⟨Z1317,Z5967,Z1317,Z1317⟩,⟨Z2183,Z6845,Z2183,Z2183⟩,⟨Z3460,(R (R Z7417 u83 83) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z561,Z5225,Z561,Z561⟩,⟨(R Z1516 u85 85),(R Z6178 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2342,Z6982,Z2342,Z2342⟩,⟨Z3879,(R (R Z7587 u61 61) u83 83),Z3879,Z3879⟩⟩,⟨⟨Z738,Z5376,Z738,Z738⟩,⟨(R u96 Z1655 96),(R Z6410 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),(R Z7145 u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4853,(R (R Z7816 u37 37) u61 61),Z4853,Z4853⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5039,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5733,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3158,Z7309,Z3158,Z3158⟩⟩,⟨⟨Z377,Z5141,Z377,Z377⟩,⟨Z1374,(R Z6036 u74 74),Z1374,Z1374⟩,⟨Z2212,(R Z6884 u74 74),Z2212,Z2212⟩,⟨Z3616,(R (R Z7466 u37 37) u123 123),Z3616,Z3616⟩⟩,⟨⟨(R Z617 u74 74),Z5264,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z6238,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z7016 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z4749,(R (R Z7620 u83 83) u116 116),Z4749,Z4749⟩⟩,⟨⟨Z777,Z5406,Z777,Z777⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6506,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7177 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z4888⟩⟩,⟨⟨⟨Z276,Z5066,Z276,Z276⟩,⟨(R u32 Z1216 32),Z5785,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R Z6773 u116 116),Z2083,Z2083⟩,⟨(R u119 Z3252 119),(R Z7347 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u65 Z452 65),Z5158,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1414 32),(R Z6080 u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2259 48),(R Z6907 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3708,(R (R Z7500 u61 61) u83 83),Z3708,Z3708⟩⟩,⟨⟨Z660,Z5297,Z660,Z660⟩,⟨(R u32 Z1581 32),(R Z6292 u61 61),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z7053,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4774,(R (R Z7711 u37 37) u61 61),Z4774,Z4774⟩⟩,⟨⟨Z923,Z5520,Z923,Z923⟩,⟨(R Z1866 u99 99),(R (R Z6607 u37 37) u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7205 u74 74),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4948,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1014,Z5603,Z1014,Z1014⟩,⟨(R u118 Z1953 118),(R (R Z6670 u61 61) u116 116),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7246 u74 74) u123 123),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z320,Z5092,Z320,Z320⟩,⟨Z1281,Z5865,Z1281,Z1281⟩,⟨Z2151,(R (R Z6816 u83 83) u123 123),Z2151,Z2151⟩,⟨Z3397,(R Z7395 u123 123),Z3397,Z3397⟩⟩,⟨⟨Z542,Z5189,Z542,Z542⟩,⟨(R u21 Z1483 21),Z6142,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2327,Z6949,Z2327,Z2327⟩,⟨Z3832,(R Z7550 u123 123),Z3832,Z3832⟩⟩,⟨⟨Z697,Z5353,Z697,Z697⟩,⟨(R u96 Z1643 96),(R Z6350 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),(R (R Z7106 u61 61) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4816,(R (R Z7758 u61 61) u116 116),Z4816,Z4816⟩⟩⟩,⟨⟨⟨Z182,Z5013,Z182,Z182⟩,⟨(R u21 Z1100 21),Z5692,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u35 Z1995 35),(R Z6729 u123 123),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R (R Z7281 u74 74) u116 116) u123 123),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z349,Z5124,Z349,Z349⟩,⟨Z1338,(R Z5980 u83 83),Z1338,Z1338⟩,⟨(R Z2187 u74 74),(R (R Z6857 u37 37) u116 116),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3467,Z7434,Z3467,Z3467⟩⟩,⟨⟨Z565,Z5234,Z565,Z565⟩,⟨(R u32 Z1521 32),(R Z6190 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2346,Z6989,Z2346,Z2346⟩,⟨Z3885,(R Z7594 u83 83),Z3885,Z3885⟩⟩,⟨⟨Z746,Z5380,Z746,Z746⟩,⟨Z1712,(R (R Z6420 u37 37) u83 83),Z1712,Z1712⟩,⟨Z2645,(R (R Z7151 u37 37) u61 61),Z2645,Z2645⟩,⟨Z4861,(R Z7830 u123 123),Z4861,Z4861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5045,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1160 21),Z5746,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2048 48),(R Z6757 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3181 u61 61),(R Z7314 u116 116),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z382,Z5145,Z382,Z382⟩,⟨Z1380,Z6046,Z1380,Z1380⟩,⟨(R Z2237 u99 99),Z6890,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3620,(R Z7473 u61 61),Z3620,Z3620⟩⟩,⟨⟨Z628,Z5269,Z628,Z628⟩,⟨(R u96 Z1560 96),Z6252,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z7024 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z4754,(R (R Z7631 u61 61) u83 83),Z4754,Z4754⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5416,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u35 Z1819 35),(R Z6532 u61 61),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u119 (R u115 Z2818 115) 119),(R (R Z7182 u74 74) u116 116),(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩,Z4902⟩⟩,⟨⟨⟨Z286,Z5070,Z286,Z286⟩,⟨(R u96 Z1229 96),Z5819,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6783,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7355,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z475,Z5167,Z475,Z475⟩,⟨(R u32 Z1430 32),(R Z6098 u61 61),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6914 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3721,(R Z7516 u116 116),Z3721,Z3721⟩⟩,⟨⟨Z666,Z5304,Z666,Z666⟩,⟨(R u96 Z1601 96),Z6305,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),Z7071,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4779,(R Z7720 u116 116),Z4779,Z4779⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5543,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1870 u116 116),(R (R Z6622 u37 37) u123 123),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z7212 u74 74),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,Z4923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27676 ok27676)
