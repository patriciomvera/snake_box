import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s31970 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 7449600047) (lf 9371783754641110941742) (lf 7449600047) (lf 7449600047)) (node (lf 122609439662223) (lf 1071947981584711718) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735787) (lf 1125991174495322134) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 9371765728147973521432) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579666835849238) (lf 8855365009061525962828) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426915254343) (lf 7305577262904345001996) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511255) (lf 8781397866791225835556) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102814874558611) (lf 9150566931048665137180) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 1157533965281181708) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 9076464695083194810382) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389566557) (lf 8781695123058330501190) (lf 8389566557) (lf 8389566557))) (node (node (lf 125906229469349) (lf 8043618178033072422952) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646791) (lf 130852689133590) (lf 1646791) (lf 1646791)) (node (lf 1826977) (lf 1044916484389912596) (lf 1826977) (lf 1826977)) (lf 3506473))) (node (node (node (lf 13423149208) (lf 8855139796094808195088) (lf 13423149208) (lf 13423149208)) (node (lf 3288719377) (lf 9371765743541136310324) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1157559257941311558) (lf 14027448521) (lf 14027448521)) (node (lf 7584211049) (lf 1108000964973576214) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161191059) (lf 8043492070646436053020) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 9150666037728258162766) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 9002704739286475030540) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280234678) (lf 9224281854147646013476) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 51129237069837) (lf 6862972508620426952734) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 891801246435426318) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 8559982882616152113166) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186097745982) (lf 9076897078030818508882) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1384489) (lf 9298275998224501112872) (lf 1384489) (lf 1384489)) (node (lf 6040436811) (lf 1157536165243994138) (lf 6040436811) (lf 6040436811)) (node (lf 1908965) (lf 8560027921910960783380) (lf 1908965) (lf 1908965)) (lf 3547567))) (node (node (node (lf 41784394874893) (lf 7527109330774125920272) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686353) (lf 9372026953419035902006) (lf 16174686353) (lf 16174686353)) (node (lf 118211795902611) (lf 1157559258746617938) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846348531) (lf 7305658335394219212826) (lf 16846348531) (lf 16846348531))) (node (node (lf 99516339658901) (lf 9150359765465805717532) (lf 99516339658901) (lf 99516339658901)) (node (lf 8254906427) (lf 9372062999808240975958) (lf 8254906427) (lf 8254906427)) (node (lf 5973286937) (lf 9076545758776975998988) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360920) (lf 8781541983078813581350) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 34636696870927) (lf 7600896314765679738910) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 725164212334313492) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 8560036925811680657422) (lf 16980353181) (lf 16980353181)) (lf 2105597)) (node (node (lf 15637749927) (lf 9297996777246626889772) (lf 15637749927) (lf 15637749927)) (node (lf 5436448843) (lf 747687706754334756) (lf 5436448843) (lf 5436448843)) (node (lf 136904835899561) (lf 8781559987581718446100) (lf 136904835899561) (lf 136904835899561)) (lf 3539291))) (node (node (node (lf 2080514063) (lf 9298275985030361579536) (lf 2080514063) (lf 2080514063)) (node (lf 12416622757) (lf 9298140900131284402234) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 1157562559563251828) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 8560235090792355086362) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107210772) (lf 7896044218846057807900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 141302814277665) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 9076743917160580661260) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067163835) (lf 9076843010646034153510) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 270367) (lf 8043735266125826129950) (lf 270367) (lf 270367)) (node (lf 47284235075655) (lf 90170758299670) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587351) (lf 9076707889463073259534) (lf 17114587351) (lf 17114587351)) (lf 3424537)) (node (node (lf 499757) (lf 9150548925446248644652) (lf 499757) (lf 499757)) (node (lf 43435743043599) (lf 1098968479837356068) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533741) (lf 747687700647411734) (lf 8389533741) (lf 8389533741)) (lf 3449251)))) (node (node (node (node (lf 581647) (lf 7600743184681767469072) (lf 581647) (lf 581647)) (node (lf 97318524477583) (lf 8855364992568851546158) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 1157560355305472038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735727) (lf 1071965570347876374) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10035389090458612408334) (lf 9372080980121890029592) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819292327) (lf 9298140910026889052236) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 693631310174011404) (lf 47834326425623) (lf 47834326425623)) (node (lf 69277286588470) (lf 7453376408669798318116) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 120409073868947) (lf 9372062967922403770396) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341871) (lf 1157559254048997388) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 891790796242731022) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 9003083073541012045894) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125356406538405) (lf 7896107275837910876200) (lf 125356406538405) (lf 125356406538405)) (node (lf 14564270279) (lf 141303753916438) (lf 14564270279) (lf 14564270279)) (node (lf 1810593) (lf 6125012668180596998164) (lf 1810593) (lf 1810593)) (lf 3391797))) (node (node (node (lf 13624254603) (lf 6862900443329807499280) (lf 13624254603) (lf 13624254603)) (node (lf 3288670225) (lf 8855419039062914973748) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 1157562556476244038) (lf 16174948557) (lf 16174948557)) (node (lf 7584161841) (lf 1108016358136594454) (lf 7584161841) (lf 7584161841))) (node (node (lf 1220629) (lf 9371657643955939688476) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 9372081009808703979598) (lf 12416639129) (lf 12416639129)) (node (lf 1108004270019068102) (lf 7453223273088327909388) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66528440393785) (lf 9076743930354720194596) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736230924) (lf 9297942726354516951070) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 1157540562485264398) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 6125057700878335901710) (lf 8389369933) (lf 8389369933)) (lf 140204578824415)) (node (node (lf 57728185999397) (lf 7600842279266732589100) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314784459) (lf 1044923634571608090) (lf 129207314784459) (lf 129207314784459)) (node (lf 1876133) (lf 7453232284685629177876) (lf 1876133) (lf 1876133)) (lf 3539273))) (node (node (node (lf 95118293049483) (lf 9371783738148436525072) (lf 95118293049483) (lf 95118293049483)) (node (lf 12550840467) (lf 8043699252721969889338) (lf 12550840467) (lf 12550840467)) (node (lf 981902380739747986) (lf 1157555961688080488) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056435) (lf 8781397861293667696666) (lf 2056435) (lf 2056435))) (node (node (lf 810733705035423890) (lf 6862972507520915324956) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685107355) (lf 9372026973210245202010) (lf 12685107355) (lf 12685107355)) (node (lf 16711885015) (lf 8560181039900245147660) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 7748542329347709157414) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52228882882575) (lf 8855274911780210950174) (lf 52228882882575) (lf 52228882882575)) (node (lf 14295867593) (lf 891801246838079508) (lf 14295867593) (lf 14295867593)) (node (lf 6376087583) (lf 9224119712466432475150) (lf 6376087583) (lf 6376087583)) (lf 3449251)) (node (node (lf 128105521160357) (lf 7896125292435443646508) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432139) (lf 891802894830452772) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 9003083046053221351444) (lf 132506789159081) (lf 132506789159081)) (lf 3473761))) (node (node (node (lf 3154370575) (lf 6715317487938654404632) (lf 3154370575) (lf 3154370575)) (node (lf 12685058197) (lf 9298276008120105762874) (lf 12685058197) (lf 12685058197)) (node (lf 14295916693) (lf 6051171644292049518604) (lf 14295916693) (lf 14295916693)) (node (lf 136905641205941) (lf 8781695098869074690074) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563877013) (lf 9297996768450533867548) (lf 14563877013) (lf 14563877013)) (node (lf 12685107357) (lf 141304022384673) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 9224416948942327840780) (lf 52232909840411) (lf 52232909840411)) (node (lf 138004481663163) (lf 9224471006431507546150) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319071) (lf 9298140884738121613342) (lf 1319071) (lf 1319071)) (node (lf 14362935495) (lf 91268122460182) (lf 14362935495) (lf 14362935495)) (node (lf 17114587295) (lf 9002956941965119864846) (lf 17114587295) (lf 17114587295)) (lf 3375389)) (node (node (lf 103915460010125) (lf 9298140892434703007788) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 1125990077601628196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8322416684) (lf 1044925280483049494) (lf 8322416684) (lf 8322416684)) (lf 3375485)))) (node (node (node (node (lf 1179981587828359182) (lf 6641530507245635469328) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 131403384938639) (lf 8855419035764380090414) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 1157536168196784198) (lf 5436465169) (lf 5436465169)) (node (lf 131407411798191) (lf 1044946171204288534) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 114908697059469) (lf 6641539521041959993372) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 9298276018015710412876) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 945832893064855564) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 9002902910864219226148) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8043618172539944263818) (lf 6420241643651337650206) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 141296773808142) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 1071934784021905422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 8781695125257353756746) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3154452519) (lf 9150512894450206359592) (lf 3154452519) (lf 3154452519)) (node (lf 15638143177) (lf 1157515274522755098) (lf 15638143177) (lf 15638143177)) (node (lf 2105553) (lf 8559982885914686996500) (lf 2105553) (lf 2105553)) (lf 3506491))) (node (node (node (lf 909811796654784651) (lf 9371657637358869921808) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879702697) (lf 9372080995515052818484) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 1157552661139882058) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804336) (lf 7305649328194964455450) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46732801187861) (lf 6641602571436743295004) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 8855419057754612645974) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 9002749775282748817420) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943288) (lf 9076843009546522525732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117288054694580748428) (lf 8855247890182446678046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2105535) (lf 1098966829294845966) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 8560027918612425900046) (lf 14832853197) (lf 14832853197)) (lf 9445881521099197104318)) (node (node (lf 97318121824421) (lf 9297942734051098345516) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416439435) (lf 1098966830100152346) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129453998121) (lf 9224119715764967358484) (lf 62129453998121) (lf 62129453998121)) (lf 3424597))) (node (node (node (lf 112711552868493) (lf 8043708236831480463376) (lf 112711552868493) (lf 112711552868493)) (node (lf 133053122248850) (lf 8855364999165921312826) (lf 133053122248850) (lf 133053122248850)) (node (lf 1744981) (lf 1157562558757945448) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 7453376403172240179226) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087519273109) (lf 6863008536317934354460) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16845856923) (lf 9298276037806919712880) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 9224263826554996965388) (lf 14564368537) (lf 14564368537)) (node (lf 68727731871803) (lf 9224281855247157641254) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550765582) (lf 8043681222930297585694) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125358554317000) (lf 1157540562887917588) (lf 125358554317000) (lf 125358554317000)) (node (lf 8523604047) (lf 8781541969884674048014) (lf 8523604047) (lf 8523604047)) (lf 3358983)) (node (node (lf 3892690988) (lf 9298077842039919706156) (lf 3892690988) (lf 3892690988)) (node (lf 14027432077) (lf 945846090358997028) (lf 14027432077) (lf 14027432077)) (node (lf 1080992018976014504) (lf 891797393312530454) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375473))) (node (node (node (lf 113811198713999) (lf 6862900447727854010392) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154581) (lf 8855401035659521736776) (lf 16443154581) (lf 16443154581)) (node (lf 134704738771093) (lf 7748272099076415275020) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 9076870025646728658970) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 8043699236229295472668) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 88520081457164) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 5682263785514463297550) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 9002920943954426413126) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 9298275992726942973982) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 108860308766742) (lf 57730333745223) (lf 57730333745223)) (node (lf 761945) (lf 9003083042754686468110) (lf 761945) (lf 761945)) (lf 3490077)) (node (node (lf 103365905588364) (lf 9372026947921477763116) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 891803994342080550) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 1125990074983677974) (lf 69826572574799) (lf 69826572574799)) (lf 3473789)))) (node (node (node (node (lf 13490266265) (lf 7600761199080276983824) (lf 13490266265) (lf 13490266265)) (node (lf 1071961176731410574) (lf 9298239972726016966702) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 1157552660871446598) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913600174) (lf 1126010965704917014) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14027202705) (lf 7526983236581629083676) (lf 14027202705) (lf 14027202705)) (node (lf 3825639465) (lf 8043744299713359953998) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1125976880844029964) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 8560199067492894195748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15944730714125) (lf 8043555122140730982430) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 738668412871671822) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 6051225688587089690638) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826975227967) (lf 8781695129655400267858) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100067236446375) (lf 9298140890235679752232) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 891797393312587802) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990885) (lf 9224065672569438814228) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 42334217707533) (lf 8043555114444149587984) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 9371846809433940754486) (lf 11879686289) (lf 11879686289)) (node (lf 5772050515) (lf 1157562556744679498) (lf 5772050515) (lf 5772050515)) (node (lf 16577896691) (lf 8781388854094412939290) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 7822194192156302082076) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 9150666042126304673878) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 7748380185467472363532) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 9076897052742051069988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 9297978755151535980574) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 1125988427059118094) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 9224110705267177717774) (lf 16980353237) (lf 16980353237)) (lf 1056893)) (node (node (lf 11879653543) (lf 9371765739143089799212) (lf 11879653543) (lf 11879653543)) (node (lf 1053955576194228362) (lf 1125988427864424474) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 61579698176040) (lf 9002902902068126203924) (lf 61579698176040) (lf 61579698176040)) (lf 3359067))) (node (node (node (lf 918828891648401546) (lf 8855419019271705673744) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325524299813) (lf 9298122885732774887482) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135158293) (lf 1157560360137310318) (lf 64327135158293) (lf 64327135158293)) (node (lf 68177774944308) (lf 9002902905366661087258) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 47832447000599) (lf 7379535384781250838556) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 88520216551438) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 9224281840953506480140) (lf 1794139) (lf 1794139)) (node (lf 68177976049722) (lf 9076743931454231822374) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 999903581619609754) (lf 8043708244528061857822) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15302557900) (lf 1157559254585868308) (lf 15302557900) (lf 15302557900)) (node (lf 14967070927) (lf 7748542316153569624078) (lf 14967070927) (lf 14967070927)) (lf 3457297)) (node (node (lf 1417261) (lf 9371873825534146887724) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 1157552658589745188) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1071941381091704854) (lf 16040943819) (lf 16040943819)) (lf 3539313))) (node (node (node (lf 927837190414786698) (lf 6641602569237720039448) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499191) (lf 9372026963314640552008) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 9076437672385918910476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150688575524852891828) (lf 7305658340891777351716) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 49481915793435) (lf 8855392004271011168284) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341815) (lf 738678858970333196) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 7453151216593801478158) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615733) (lf 8781596043866528170054) (lf 8389615733) (lf 8389615733))) (node (node (lf 3489988645) (lf 7379517376979811090472) (lf 3489988645) (lf 3489988645)) (node (lf 1477237858288402505) (lf 115459526115350) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1827037) (lf 747678904554274836) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 3288719399) (lf 7600896323561772761134) (lf 3288719399) (lf 3288719399)) (node (lf 113813078204559) (lf 945847186716147745) (lf 113813078204559) (lf 113813078204559)) (node (lf 69276749652046) (lf 1044926379994693654) (lf 69276749652046) (lf 69276749652046)) (lf 3383707))))) (node (node (node (node (node (lf 1196170) (lf 3539327) (lf 1196170) (lf 1196170)) (node (lf 7449468943) (lf 9298077843139431333934) (lf 7449468943) (lf 7449468943)) (node (lf 131405532684431) (lf 1157555957258895398) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 909835981346619414) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898509) (lf 8043618169236979400728) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512784544570728470) (lf 9298086866831360507980) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 65427317907539) (lf 7453151215494289850380) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440148023) (lf 9002758795676143108132) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407060603027) (lf 9298140883638609985564) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 1157536164304470028) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 693632409685639182) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389566525) (lf 9003056051943247773766) (lf 8389566525) (lf 8389566525))) (node (node (lf 125906229502117) (lf 9297996775047603634216) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 141303216979990) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810649) (lf 1071938082556788756) (lf 1810649) (lf 1810649)) (lf 3522857))) (node (node (node (lf 109962438312080) (lf 9150287701274697891856) (lf 109962438312080) (lf 109962438312080)) (node (lf 7583703087) (lf 8043618184630142189620) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 1107994370789785670) (lf 16174948559) (lf 16174948559)) (node (lf 7584211025) (lf 1126015363751493654) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269907) (lf 8855148809891132719132) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 9298239990318203011150) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 9076491715581447454732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8560235096289913225252) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 7600842271570151194654) (lf 51131384569877) (lf 51131384569877)) (node (lf 1056831) (lf 1157533965415399438) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 8781343811501069385742) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711701987074490430) (lf 9003083092232709718120) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 31338833174565) (lf 9372062974519473537064) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416455883) (lf 945840589646340122) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241445) (lf 8781388850795878055956) (lf 15638241445) (lf 15638241445)) (lf 3424585))) (node (node (node (lf 86321394720907) (lf 7600896307069098344464) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550856885) (lf 9372062982216054931510) (lf 12550856885) (lf 12550856885)) (node (lf 120410819158163) (lf 1157560358258262098) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880275) (lf 7453232287984164061210) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 9297933718055750565916) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624193450011) (lf 9372081014206750490710) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 9224119711366920847372) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360888) (lf 9002902911963730853926) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882915343) (lf 7822257243650597011486) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 1157509776561881108) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 8781397854696597929998) (lf 6376087639) (lf 6376087639)) (lf 2105593)) (node (node (lf 11879653541) (lf 9371783753541599313964) (lf 11879653541) (lf 11879653541)) (node (lf 6241755211) (lf 1157516374705487908) (lf 6241755211) (lf 6241755211)) (node (lf 128108474212521) (lf 9002920916466635718676) (lf 128108474212521) (lf 128108474212521)) (lf 3375457))) (node (node (node (lf 25840603766799) (lf 9372080975723843518480) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622741) (lf 9371927876426256826426) (lf 12416622741) (lf 12416622741)) (node (lf 14832804051) (lf 1126035157578367094) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028069) (lf 8781596019677272358938) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028833030774806) (lf 8043618171436002656284) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107741) (lf 141303216980001) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 9224317869750525509644) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067032763) (lf 9003083055948826001446) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 8043744273325080887326) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 141298250317846) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 9224281842053018107918) (lf 14967038111) (lf 14967038111)) (lf 3473689)) (node (node (lf 368653) (lf 9298122878036193493036) (lf 368653) (lf 368653)) (node (lf 61029271330891) (lf 1098968477689872420) (lf 61029271330891) (lf 61029271330891)) (node (lf 7583932461) (lf 891802890870751254) (lf 7583932461) (lf 7583932461)) (lf 3473785)))) (node (node (node (node (lf 319511) (lf 9297843639466133225488) (lf 319511) (lf 319511)) (node (lf 131403519221927) (lf 9150512897748741242926) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 1125991177113255974) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191861423) (lf 1098987168514752534) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10035389090458612408332) (lf 6198817663272125448220) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16577454263) (lf 9150666036628746534988) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003799) (lf 738667307118805004) (lf 65426781003799) (lf 65426781003799)) (node (lf 65978684325942) (lf 7748524313849688014884) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 6862900449933387776138) (lf 9372080982320913285148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 1157562552583929868) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 909805195020648462) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 9076870049835984470086) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125356406571173) (lf 9371846801737359360040) (lf 125356406571173) (lf 125356406571173)) (node (lf 15638012103) (lf 137449758998550) (lf 15638012103) (lf 15638012103)) (node (lf 1777873) (lf 7305604288900155785236) (lf 1777873) (lf 1777873)) (lf 3359031))) (node (node (node (lf 10403045515) (lf 8043492064049366286352) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 9150666023434607001652) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 945866983227408458) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 1126030756914511894) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 29139004497941) (lf 6862945485923151052828) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 9298239993616737894484) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101254) (lf 7748371178268217606156) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 66528440295513) (lf 9224317882944665042980) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 86322065875085) (lf 9371729702649489375262) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564857) (lf 1157552657113350158) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 7305649321597894688782) (lf 6241755165) (lf 6241755165)) (lf 140204578824383)) (node (node (lf 10920724719606218145828) (lf 8043564137036567134252) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 120410282221707) (lf 1157552657918656538) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908841) (lf 7748380189865518874644) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 112710479093899) (lf 8043699229632225706000) (lf 112710479093899) (lf 112710479093899)) (node (lf 12550856851) (lf 8855355991966666555450) (lf 12550856851) (lf 12550856851)) (node (lf 1089988771796639890) (lf 1157559260223012968) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1990867) (lf 9002758790178584969242) (lf 1990867) (lf 1990867))) (node (node (lf 954848893111279762) (lf 8043564128240474112028) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16845873339) (lf 9298276025712291807322) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 8781541968785162420236) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 8560199068592405823526) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431767) (lf 9150422816960100646942) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369609417) (lf 1157533965818052628) (lf 15369609417) (lf 15369609417)) (node (lf 6376054863) (lf 7453376396575170412558) (lf 6376054863) (lf 6376054863)) (lf 3482023)) (node (node (lf 15637749925) (lf 8043699245025388494892) (lf 15637749925) (lf 15637749925)) (node (lf 14832738507) (lf 1157533966891794468) (lf 14832738507) (lf 14832738507)) (node (lf 136904835670185) (lf 9076870022348193775636) (lf 136904835670185) (lf 136904835670185)) (lf 3490145))) (node (node (node (lf 43433863667727) (lf 6862891440528599253016) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443220149) (lf 9372062984415078187066) (lf 16443220149) (lf 16443220149)) (node (lf 134704470319253) (lf 6124958620587021942796) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641074869) (lf 9003056027753991962650) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454292) (lf 9371783744745506291740) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091067) (lf 137449759055994) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 9003083041655174840332) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134042) (lf 7748542346939895201862) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319069) (lf 9371927861033094037534) (lf 1319069) (lf 1319069)) (node (lf 14362984647) (lf 141298384551958) (lf 14362984647) (lf 14362984647)) (node (lf 778329) (lf 9224317870850037137422) (lf 778329) (lf 778329)) (lf 3391773)) (node (node (lf 846773498580074636) (lf 9371927868729675431980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 1157562554194542628) (lf 114912858300615) (lf 114912858300615)) (node (lf 7516815404) (lf 1071946878649925654) (lf 7516815404) (lf 7516815404)) (lf 3391869)))) (node (node (node (node (lf 11342651537) (lf 6715317483540607893520) (lf 11342651537) (lf 11342651537)) (node (lf 855780697969049742) (lf 9298140893534214635566) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 945864784204152902) (lf 5436448841) (lf 5436448841)) (node (lf 140203773255855) (lf 1071967769371164694) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 11879456911) (lf 6715326497336932417564) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 9372062994310682837068) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1044912086343401484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775308983) (lf 9076689887159191650340) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8043618171440365453450) (lf 6862963501421172195358) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 725164211931660302) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 1098956382188781582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 9224416983027188301898) (lf 2089087) (lf 2089087))) (node (node (lf 3691372583) (lf 9298086847040151207976) (lf 3691372583) (lf 3691372583)) (node (lf 1777865) (lf 747682203089248282) (lf 1777865) (lf 1777865)) (node (lf 1712289) (lf 8781343814799604269076) (lf 1712289) (lf 1712289)) (lf 3522875))) (node (node (node (lf 1155085) (lf 6862963493724590800912) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 8043618185729653817398) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1157555959674814538) (lf 1728595) (lf 1728595)) (node (lf 1153054011731607728) (lf 7453223280784909303834) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 46182978256917) (lf 6862963500321660567580) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416524441) (lf 9150566962934502342742) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 9076536751577721241612) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 9224416962136467374116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939732) (lf 9150395795362336374814) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548473) (lf 1157559254183215118) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 8781388847497343172622) (lf 16980353243) (lf 16980353243)) (lf 9445881518900173848766)) (node (node (lf 101716168335525) (lf 9371729710346070769708) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314768011) (lf 1157559254988521498) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500509225) (lf 7748524305053594992660) (lf 66527500509225) (lf 66527500509225)) (lf 3473749))) (node (node (node (lf 112711552966797) (lf 9298086833846011674640) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053390684306) (lf 9371873833230728282170) (lf 133053390684306) (lf 133053390684306)) (node (lf 64327403610195) (lf 1099009158747635745) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305913909) (lf 7748524308352129875994) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080579607) (lf 7896026204447548293148) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065261210) (lf 9372063014101892137072) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 7748542315054057996300) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 8560235097389424853030) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 122608365592719) (lf 8043699237328807100446) (lf 122608365592719) (lf 122608365592719)) (node (lf 14228750536) (lf 1044923634168954900) (lf 14228750536) (lf 14228750536)) (node (lf 6375989279) (lf 9002902898769591320590) (lf 6375989279) (lf 6375989279)) (lf 3383707)) (node (node (lf 376876) (lf 9371864818334892130348) (lf 376876) (lf 376876)) (node (lf 14832738445) (lf 1157540563961659428) (lf 14832738445) (lf 14832738445)) (node (lf 1117020815994978472) (lf 909811792090447894) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457393))) (node (node (node (lf 113811198697611) (lf 8043492068447412797464) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702591025317) (lf 9150548940839411433544) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 8559928838321111941132) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 9076897047244492931098) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50031738724379) (lf 9371864809538799108124) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 141296639590412) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 6051198666989325418510) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 9076707920249398837318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29140078370853) (lf 9372080983420424912926) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 141300532297750) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1056857) (lf 9076897040647423164430) (lf 1056857) (lf 1056857)) (lf 3522845)) (node (node (lf 103365704188044) (lf 9298276000423524368428) (lf 103365704188044) (lf 103365704188044)) (node (lf 131405666967695) (lf 1157533967026012198) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 891803990382395414) (lf 69826572574767) (lf 69826572574767)) (lf 3506557)))) (node (node (node (node (lf 11275534480) (lf 7822122127965194256400) (lf 11275534480) (lf 11275534480)) (node (lf 8781505959783715618958) (lf 9372026949020989390894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 1071965573770756166) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788145326) (lf 1044950569250865174) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7674638256168252850316) (lf 7600770212876601507868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9298122896727891165262) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 6125012663782550487052) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822294) (lf 8781559996377811468324) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 33537051025429) (lf 8855211861385427648542) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 1157515273717448718) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 6125012664882062114830) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186634747998) (lf 9076843034835289964626) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11678318759) (lf 9371927866530652176424) (lf 11678318759) (lf 11678318759)) (node (lf 49483258363979) (lf 891801247240732698) (lf 49483258363979) (lf 49483258363979)) (node (lf 1990891) (lf 7305649324896429572116) (lf 1990891) (lf 1990891)) (lf 3473729))) (node (node (node (lf 42334217805837) (lf 9297933711458680799248) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 9371864823832450269238) (lf 16174686381) (lf 16174686381)) (node (lf 6040485971) (lf 1044950573076250706) (lf 6040485971) (lf 6040485971)) (node (lf 16846332147) (lf 9002749782979330211866) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339626131) (lf 7895981168451274506268) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124059) (lf 9298239994716249522262) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 8560036924712169029644) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456441) (lf 7453376409769309945894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 17044242358287) (lf 9371765731446508404766) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 1157562552718147598) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 7305658328797149446158) (lf 14832803997) (lf 14832803997)) (lf 1056889)) (node (node (lf 128104984289447) (lf 7527109346167288709164) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173263995018) (lf 1157562553523453978) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 65977744687144) (lf 9076689878363098628116) (lf 65977744687144) (lf 65977744687144)) (lf 3391835))) (node (node (node (lf 918828892453707914) (lf 9298140877041540218896) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64324987297813) (lf 9371909862027747311674) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200349672429731860) (lf 1126030759531855982) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 65978550091828) (lf 9076689881661633511450) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 3691241495) (lf 7527109337371195686940) (lf 3691241495) (lf 3691241495)) (node (lf 8389107771) (lf 88520619204628) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 8560235083095773691916) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277487677498) (lf 9224317884044176670758) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 8191210140627843104910) (lf 8855364983772758523934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 1157560354097512468) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 8560199055398266290190) (lf 17114587355) (lf 17114587355)) (lf 3490065)) (node (node (lf 401453) (lf 9150539918246993887276) (lf 401453) (lf 401453)) (node (lf 61028331806795) (lf 1071946882073083940) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250187) (lf 1098962979258581014) (lf 16846250187) (lf 16846250187)) (lf 3375481))) (node (node (node (lf 927837191354318991) (lf 7527046284777389129752) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424767508519) (lf 9298276015816687157320) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 666609712141336588) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 7453232293481722200100) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 49481915809819) (lf 8043744272225569259548) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341807) (lf 1157515273583230988) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 7748299121773691174926) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084797) (lf 9002956972751445442630) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3490021413) (lf 8855256902879259574312) (lf 3490021413) (lf 3490021413)) (node (lf 14027399367) (lf 141301337702422) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 891794094777614356) (lf 1827033) (lf 1827033)) (lf 3408169)) (node (node (lf 7449485359) (lf 8043618181331607306286) (lf 7449485359) (lf 7449485359)) (node (lf 122609439694991) (lf 1157540564095877158) (lf 122609439694991) (lf 122609439694991)) (node (lf 69276749652014) (lf 1071947978161569814) (lf 69276749652014) (lf 69276749652014)) (lf 3408255))))) (node (node (node (node (node (lf 188431) (lf 5756068777307456864272) (lf 188431) (lf 188431)) (node (lf 61026049777679) (lf 9371864819434403758126) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 1098969576328445985) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090799) (lf 945864778902454294) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10035389081661512728588) (lf 9371864807339775852568) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639143) (lf 8855401037858544992332) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470487) (lf 7748299120674179547148) (lf 52232641470487) (lf 52232641470487)) (node (lf 69826975031351) (lf 9076545771971115532324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102814874558603) (lf 9371927859933582409756) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 1157552656979132428) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 738668406630432782) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658288700) (lf 9076843028238220197958) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98967590600869) (lf 9371783751342576058408) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399367) (lf 134151224066070) (lf 14027399367) (lf 14027399367)) (node (lf 1810641) (lf 1125981278890541076) (lf 1810641) (lf 1810641)) (lf 3359023))) (node (node (node (lf 9597722763) (lf 9297861653864642740240) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 9371864822732938641460) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 1157560357452955718) (lf 14027448465) (lf 14027448465)) (node (lf 7584210993) (lf 1071984262045827094) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161240211) (lf 9150296715071022415900) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 9298276019115222040654) (lf 12416639157) (lf 12416639157)) (node (lf 999917878962176198) (lf 6125057699778824273932) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528440393833) (lf 8781596025174830497828) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280084) (lf 8043564129339985739806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 909815644944941070) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 9002704740385986658318) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889967) (lf 9224480053213180903534) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727112241189) (lf 9372080988917983051816) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206509478091) (lf 945844442769276954) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007269) (lf 9076536755975767752724) (lf 2007269) (lf 2007269)) (lf 3457353))) (node (node (node (lf 95117487743115) (lf 8043618164838932889616) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405011) (lf 9372080996614564446262) (lf 12282405011) (lf 12282405011)) (node (lf 120410953375891) (lf 1157562557281550418) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023667) (lf 7748380193164053757978) (lf 2023667) (lf 2023667))) (node (node (lf 117110136316053) (lf 9371720694350722990108) (lf 117110136316053) (lf 117110136316053)) (node (lf 8254873627) (lf 9150666044325327929434) (lf 8254873627) (lf 8254873627)) (node (lf 14564384981) (lf 7453376395475658784780) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812229816) (lf 9076689888258703278118) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52231030431771) (lf 7896044219945569435678) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 747686058761961492) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 9002758783581515202574) (lf 6376087631) (lf 6376087631)) (lf 2105585)) (node (node (lf 128104984289445) (lf 7896107278036934131756) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996941) (lf 891802890870751265) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803273) (lf 9002956945263654748180) (lf 136905372803273) (lf 136905372803273)) (lf 3408225))) (node (node (node (lf 43432789811215) (lf 5829873772398985314328) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9298239979323086733370) (lf 16443187381) (lf 16443187381)) (node (lf 134705007206611) (lf 1157562559697469558) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 9002956948562189631514) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028833030774804) (lf 8855274910680699322396) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107381) (lf 141303619682337) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 8781695091172493295628) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578791643) (lf 9224443984833743274022) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 270361) (lf 8855419026968287068190) (lf 270361) (lf 270361)) (node (lf 117661570236615) (lf 91262015512598) (lf 117661570236615) (lf 117661570236615)) (node (lf 17114587343) (lf 8560235084195285319694) (lf 17114587343) (lf 17114587343)) (lf 3490073)) (node (node (lf 3020201997) (lf 8855419034664868462636) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 1157559255659610148) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389238829) (lf 909817289648668694) (lf 8389238829) (lf 8389238829)) (lf 3506553)))) (node (node (node (node (lf 581655) (lf 5829873768000938803216) (lf 581655) (lf 581655)) (node (lf 105015105872015) (lf 9298086850338686091310) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 1157562554328760358) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 1126008766681628694) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956877) (lf 6346391615862070296604) (lf 9731956877) (lf 9731956877)) (node (lf 16577388711) (lf 9298239989218691383372) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907527) (lf 747674506507763724) (lf 65427317907527) (lf 65427317907527)) (node (lf 69277219209270) (lf 8560181053094384680996) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 8043492070650799079562) (lf 6862945487022662680606) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 1157506477624295438) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 945833992576483342) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975676) (lf 9224471024023693590598) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1368103) (lf 9371864816135868874792) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 141304022384662) (lf 15638077641) (lf 15638077641)) (node (lf 2105561) (lf 7453178241490100633620) (lf 2105561) (lf 2105561)) (lf 3359035))) (node (node (node (lf 13624270987) (lf 8855148803294062952464) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 9298239976024551850036) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 1157540566511796298) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 1126034055449444374) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190542357) (lf 8043537106642709839900) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 9372026969911710318676) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951430) (lf 8560027917512914272268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 8781695104366632828964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 121506572230797) (lf 6862999530218191224862) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 1071945231530573838) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 7453223274187839537166) (lf 8389369885) (lf 8389369885)) (lf 9445881521099734106334)) (node (node (lf 10920940896786848227366) (lf 8855220876281263800364) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 129206375243915) (lf 1071945232335880218) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528037642313) (lf 8560036929110215540756) (lf 66528037642313) (lf 66528037642313)) (lf 3539279))) (node (node (node (lf 112711552835723) (lf 9298077826646756917264) (lf 112711552835723) (lf 112711552835723)) (node (lf 102266796671122) (lf 9371864826031473524794) (lf 102266796671122) (lf 102266796671122)) (node (lf 1089990970819895442) (lf 1157560359734657128) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2007157) (lf 9076545766473557393434) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 6862999529118679597084) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325083) (lf 9372063002007264231514) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 9002902897670079692812) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 9002920926362240368678) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550798358) (lf 9297996769550045495326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15369674953) (lf 909815645347594260) (lf 15369674953) (lf 15369674953)) (node (lf 8523604055) (lf 7748524301755060109326) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 8560118009301034123428) (lf 8855355984270085161004) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980237) (lf 1157536165915082788) (lf 13758980237) (lf 13758980237)) (node (lf 1117024664621449416) (lf 738675003700232214) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3514795))) (node (node (node (lf 96216999387275) (lf 7895909108658213191704) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148056213) (lf 8855365006862502707272) (lf 12148056213) (lf 12148056213)) (node (lf 16443449557) (lf 7305550241306580729868) (lf 16443449557) (lf 16443449557)) (node (lf 139104664461525) (lf 9076843004048964386842) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 8043681221830785957916) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 639588115115261964) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 9076870017950147264524) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 8560199086184591867974) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319065) (lf 9298239963929923944478) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 108856349040662) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 8781695092272004923406) (lf 778321) (lf 778321)) (lf 3440925)) (node (node (lf 103365905588388) (lf 9150666019036560490540) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300559) (lf 891803990382395425) (lf 114912858300559) (lf 114912858300559)) (node (lf 8322121772) (lf 1098968476816801814) (lf 8322121772) (lf 8322121772)) (lf 3416479)))) (node (node (node (node (lf 13490135185) (lf 6862891436130552741904) (lf 13490135185) (lf 13490135185)) (node (lf 1071961176731410598) (lf 9371927869829187059758) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965261) (lf 1157540566243360838) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 1098989367538040854) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14026940559) (lf 6862900449926877265948) (lf 14026940559) (lf 14026940559)) (node (lf 3825655833) (lf 9372081008709192351820) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1098955282677153804) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 9224263839749136498724) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8043618172539877081226) (lf 7379472335485979164702) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 738668406630522894) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 1107963581577740302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243729007) (lf 9003083075740035301450) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 29689901285415) (lf 8855401018067335692328) (lf 29689901285415) (lf 29689901285415)) (node (lf 1908937) (lf 747686059164614682) (lf 1908937) (lf 1908937)) (node (lf 9445732885817342951584) (lf 9002704743684521541652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375425))) (node (node (node (lf 24740957921293) (lf 7527046280379342618640) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 8855337975369133785142) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 1157559258209747018) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464106941382832) (lf 7748371185964799000602) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86321931657363) (lf 7527046286976412385308) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622825) (lf 9298140915524447191126) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 9224110704167666089996) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 9003083054849314373668) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 6863008537417445982238) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 1107974028549603342) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 9002749776382260445198) (lf 14832853149) (lf 14832853149)) (lf 2105473)) (node (node (lf 11342766245) (lf 7822230229749414133804) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173398221003) (lf 1107974029354909722) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 65978214719560) (lf 8560181044298291658772) (lf 65978214719560) (lf 65978214719560)) (lf 3424599))) (node (node (node (lf 774704907479523466) (lf 9298113855443775946768) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133053390700690) (lf 8043735281518988918842) (lf 133053390700690) (lf 133053390700690)) (node (lf 48933972369429) (lf 1099009161767583854) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329169461) (lf 8560181047596826542106) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650343447) (lf 8043600157037493141532) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 9372081028500401651824) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 8781559983183671934988) (lf 14564270233) (lf 14564270233)) (node (lf 69277555056730) (lf 8781596026274342125606) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 855771900802187406) (lf 8855355976573503766558) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15302492360) (lf 1157552657516003348) (lf 15302492360) (lf 15302492360)) (node (lf 8523603999) (lf 9076689875064563744782) (lf 8523603999) (lf 8523603999)) (lf 3408145)) (node (node (lf 475180) (lf 8855364991469339918380) (lf 475180) (lf 475180)) (node (lf 990906280989769868) (lf 1044925280483049505) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1117024664621220008) (lf 945840589646282774) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3482023))) (node (node (node (lf 783713206245908618) (lf 8855148807692109463576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025301) (lf 9371909869724328706120) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 8781289767206029213708) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040563618513076) (lf 9224470999834437779482) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50031738740763) (lf 8043708243428550230044) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 725164211797442572) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 6124985643284297842702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372076526007534436538) (lf 9224281872839343685702) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 28590255439909) (lf 8855211866882985787432) (lf 28590255439909) (lf 28590255439909)) (node (lf 1477229061658452038) (lf 111061479538710) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 729121) (lf 693635708220522516) (lf 729121) (lf 729121)) (lf 3359007)) (node (node (lf 846773498580074636) (lf 9372062976718496792620) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439695047) (lf 909818394999078950) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 909818389160312854) (lf 62129856700463) (lf 62129856700463)) (lf 3539325)))) (node (node (node (node (lf 13423018128) (lf 7895909104260166680592) (lf 13423018128) (lf 13423018128)) (node (lf 1071961176664227982) (lf 9372062977818008420398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 1157555959406379078) (lf 7583965201) (lf 7583965201)) (node (lf 1144045712696787118) (lf 1071972167417741334) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10403094675) (lf 7822131141761518780444) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 9371909873022863589454) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068499) (lf 8559982881516640485388) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144050661371822262) (lf 9002920925262728740900) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 51129237069845) (lf 9297933719155262193694) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325167) (lf 747686058359308302) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 7305604285601620901902) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634747966) (lf 9003083080138081812562) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12215189671) (lf 9298239969427482083368) (lf 12215189671) (lf 12215189671)) (node (lf 5235114059) (lf 1157533966220705818) (lf 5235114059) (lf 5235114059)) (node (lf 16242262244) (lf 7453223277486374420500) (lf 16242262244) (lf 16242262244)) (lf 3506497))) (node (node (node (lf 24191134990349) (lf 9371720687753653223440) (lf 24191134990349) (lf 24191134990349)) (node (lf 11879653521) (lf 9371900852629469298742) (lf 11879653521) (lf 11879653521)) (node (lf 6040502355) (lf 1157552661676752978) (lf 6040502355) (lf 6040502355)) (node (lf 16443662547) (lf 9076536759274302636058) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 8043555121041219354652) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624059232283) (lf 9372026971011221946454) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 8781397853597086302220) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 7748524314949199642662) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636696870935) (lf 7379535385880762466334) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 88520618328084) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 7453232281387094294542) (lf 16980353229) (lf 16980353229)) (lf 1056881)) (node (node (lf 12416524455) (lf 8043618180232095678508) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173398212746) (lf 747687700647411745) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132506789388489) (lf 9224263830953043476500) (lf 132506789388489) (lf 132506789388489)) (lf 3473755))) (node (node (node (lf 918828892453732493) (lf 9371927853336512643088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 8855419042361449857082) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 102762974726248130400632852) (lf 1157562559160598638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68177573347380) (lf 9224263834251578359834) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 47832447049751) (lf 7600896313666168111132) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 88521021857818) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278171) (lf 8781596011980690964492) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140459) (lf 8781695105466144456742) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 999903581619609742) (lf 9298086841542593069086) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 88521021014038) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 8781559984283183562766) (lf 14967070879) (lf 14967070879)) (lf 3522833)) (node (node (lf 3020201997) (lf 8043744281021662281772) (lf 3020201997) (lf 3020201997)) (node (lf 52232104534087) (lf 1157555957124677668) (lf 52232104534087) (lf 52232104534087)) (node (lf 137454927306954) (lf 1107970178647539734) (lf 137454927306954) (lf 137454927306954)) (lf 3408249))) (node (node (node (lf 927837191354310794) (lf 7822194189957278826520) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65425170161703) (lf 9372062992111659581512) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254355) (lf 6051198665889813790732) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040562678857908) (lf 7748380198661611896868) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87421711769747) (lf 9150548916650155622428) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 1157516373094875148) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 8559955861018387841038) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615709) (lf 9076743949046417866822) (lf 8389615709) (lf 8389615709))) (node (node (lf 99517413531813) (lf 9150404808059149271080) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 127554154201110) (lf 14564270279) (lf 14564270279)) (node (lf 1827025) (lf 909808493555531796) (lf 1827025) (lf 1827025)) (lf 3424553)) (node (node (lf 3154436111) (lf 8855274920576303972398) (lf 3154436111) (lf 3154436111)) (node (lf 131405532717199) (lf 1044926383820439590) (lf 131405532717199) (lf 131405532717199)) (node (lf 61580100878382) (lf 1098969576328445974) (lf 61580100878382) (lf 61580100878382)) (lf 3441023))))) (node (node (node (node (node (lf 319503) (lf 6346364587667236257808) (lf 319503) (lf 319503)) (node (lf 91277957943850287122137102) (lf 8043708253324154880046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 1157559255793827878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 1044943972181000214) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849072140) (lf 9372026936926361485336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577405111) (lf 8855419052257054507084) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003847) (lf 8781316788803793485836) (lf 65426781003847) (lf 65426781003847)) (node (lf 69277286588502) (lf 9224119724561060380708) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 120407194820755) (lf 9372026939125384740892) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228243487) (lf 1157555955514064908) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 747675606019391502) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245789) (lf 9224416980828165046342) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 125355869667493) (lf 7600959370658021179432) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107668906183) (lf 141303619682326) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105565) (lf 6051225691885624573972) (lf 2105565) (lf 2105565)) (lf 3522863))) (node (node (node (lf 10403029131) (lf 9371648630159615164432) (lf 10403029131) (lf 10403029131)) (node (lf 3288702993) (lf 8855364995867386429492) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 1126008769299300422) (lf 14027432137) (lf 14027432137)) (node (lf 7584161873) (lf 1099009158747635734) (lf 7584161873) (lf 7584161873))) (node (node (lf 1728659) (lf 9297870667660967264284) (lf 1728659) (lf 1728659)) (node (lf 12416639145) (lf 9372062995410194464846) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 7305649320498383061004) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440393817) (lf 9002956954059747770404) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663781805736280076) (lf 8855220868584682405918) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 1157536164438687758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 9076491716680959082510) (lf 6241820701) (lf 6241820701)) (lf 140204578889919)) (node (node (lf 57727649128485) (lf 6862972516317008347180) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455051) (lf 1157540563290570778) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547813) (lf 7305658332095684329492) (lf 16443547813) (lf 16443547813)) (lf 3490121))) (node (node (node (lf 112709673787531) (lf 9297996761853464100880) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953269) (lf 8043681238323460374586) (lf 16308953269) (lf 16308953269)) (node (lf 1089990970954121427) (lf 1071984265468428392) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315731) (lf 8560036932408750424090) (lf 16846315731) (lf 16846315731))) (node (node (lf 117110136348821) (lf 6715398554930970476572) (lf 117110136348821) (lf 117110136348821)) (node (lf 11585104751533025091610) (lf 9298239996915272777818) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 7748524300655548481548) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 9224263840848648126502) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636696838159) (lf 8043618172535514284062) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 1157516373631746068) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 9076545759876487626766) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 12416524453) (lf 7600977387255553949740) (lf 12416524453) (lf 12416524453)) (node (lf 5436448781) (lf 891802896977936420) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803241) (lf 8781695095570539806740) (lf 136905372803241) (lf 136905372803241)) (lf 3440993))) (node (node (node (lf 43433863553039) (lf 6346382606463792283672) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9372026955618059157562) (lf 12685058213) (lf 12685058213)) (node (lf 16443416787) (lf 639588114377064460) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028021) (lf 9076743924857162055706) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416393365) (lf 9150422815860589019164) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 141303753916449) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 9076842996352382992396) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 9076897053841562697766) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270353) (lf 9150566932148176764958) (lf 270353) (lf 270353)) (node (lf 13826064583) (lf 91270269943830) (lf 13826064583) (lf 13826064583)) (node (lf 14966972575) (lf 8781596013080202592270) (lf 14966972575) (lf 14966972575)) (lf 3522841)) (node (node (lf 97318390243469) (lf 9150566939844758159404) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197523471) (lf 1157560355171254308) (lf 61028197523471) (lf 61028197523471)) (node (lf 8322416716) (lf 945846087204503574) (lf 8322416716) (lf 8322416716)) (lf 3539321)))) (node (node (node (node (lf 581671) (lf 6346382602065745772560) (lf 581671) (lf 581671)) (node (lf 131404458746023) (lf 9371873826633658515502) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965263) (lf 909835987185123398) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485231) (lf 945866977925742614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316511015053) (lf 6420178592157042720796) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802505322663) (lf 9372026965513663807564) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 891789696731103244) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672215) (lf 8781541981979301953572) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8043618172539944263826) (lf 8043537107742221467678) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325103) (lf 88520215674894) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 1044913185855029262) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 9224480031222948347974) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 8855364989270316662824) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712329) (lf 738678859909857306) (lf 1712329) (lf 1712329)) (node (lf 1777825) (lf 7748326146669990330388) (lf 1777825) (lf 1777825)) (lf 3391803))) (node (node (node (lf 13624369291) (lf 9297870661063897497616) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 9372026952319524274228) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1044946175029739594) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731804368) (lf 6125057707475405668378) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46732801155093) (lf 6420241642551826022428) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 9372081013107238862932) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 8781388846397831544844) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 9003056033251550101540) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6936696433977169445004) (lf 8043591150937750011934) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564833) (lf 1157555955648282638) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 7748371179367729233934) (lf 14832853205) (lf 14832853205)) (lf 9445881521099733975230)) (node (node (lf 10920940896786848227364) (lf 9150368781461153497132) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 129207314800843) (lf 1157555956453589018) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 8781397857995132813332) (lf 66528037642281) (lf 66528037642281)) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 9371864802941729341456) (lf 112710479126669) (lf 112710479126669)) (node (lf 133053390700724) (lf 8043708259921224646714) (lf 133053390700724) (lf 133053390700724)) (node (lf 1089990970954113170) (lf 1126027460996972648) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727597867093) (lf 9224119719063502241818) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087519248530) (lf 8043591149838238384156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16845889723) (lf 9372081016405773746266) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 9076689873965052117004) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 9076707902657212792870) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798350) (lf 9371783745845017919518) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369674957) (lf 945837291111456788) (lf 15369674957) (lf 15369674957)) (node (lf 6376054815) (lf 8560181040999756775438) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 3959808045) (lf 9150503889449974857772) (lf 3959808045) (lf 3959808045)) (node (lf 121509793849485) (lf 945846087204503585) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621449384) (lf 747682203089190934) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539297))) (node (node (node (lf 113809185431691) (lf 8043483061248158040088) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443154597) (lf 9150512912042392404040) (lf 16443154597) (lf 16443154597)) (node (lf 14564368533) (lf 7453124193896525578252) (lf 14564368533) (lf 14564368533)) (node (lf 139104664461493) (lf 9003083049351756234778) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 32437673631771) (lf 7896125283639350624284) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 1157503178955145228) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 666610811652964366) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 8781560015069509140550) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319057) (lf 9372026940224896368670) (lf 1319057) (lf 1319057)) (node (lf 57729796874311) (lf 108862456250390) (lf 57729796874311) (lf 57729796874311)) (node (lf 778273) (lf 9003056021156922195982) (lf 778273) (lf 778273)) (lf 3473693)) (node (node (lf 96768634421388) (lf 9298239971626505338924) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405666967751) (lf 891803996489564198) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1107975676205760534) (lf 1957999) (lf 1957999)) (lf 3441021)))) (node (node (node (node (lf 13490266257) (lf 7526974222785304559632) (lf 13490266257) (lf 13490266257)) (node (lf 1071953480082833550) (lf 9150666020136072118318) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448785) (lf 1044943976006484038) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 1107996566926999574) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14026940557) (lf 7379409283991684235292) (lf 14026940557) (lf 14026940557)) (node (lf 8120639543) (lf 8855392031758801862734) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1107962482066112524) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 7748542328248197529636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 7527046288075924013086) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 738678859104550926) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 1125977980355657742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975227999) (lf 9224471026222716846154) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100617059377319) (lf 9150548923247225389096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1157516374034399258) (lf 1663051) (lf 1663051)) (node (lf 1925349) (lf 9076491719979493965844) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 42333143965709) (lf 7895981161854204739600) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 9150485880549023481910) (lf 11879686313) (lf 11879686313)) (node (lf 49483795300435) (lf 1157560357721391178) (lf 49483795300435) (lf 49483795300435)) (node (lf 1153054011328954544) (lf 8560027925209495666714) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 99516071190675) (lf 7600833263271384809500) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 9371927891819419615318) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 7305658327697637818380) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 9076870031144286797860) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615890572) (lf 8043600158137004769310) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548449) (lf 1157560353694859278) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 9076536752677232869390) (lf 14832804045) (lf 14832804045)) (lf 1056895)) (node (node (lf 128104447402149) (lf 8855247897879028072492) (lf 128104447402149) (lf 128104447402149)) (node (lf 981897982156300426) (lf 1157560354500165658) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 65978214719528) (lf 8781541973183208931348) (lf 65978214719528) (lf 65978214719528)) (lf 3539287))) (node (node (node (lf 918820095555379338) (lf 8043744265628499492880) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 8043744288718243676218) (lf 1482805) (lf 1482805)) (node (lf 64327672045651) (lf 1157559260625666158) (lf 64327672045651) (lf 64327672045651)) (node (lf 68177774944340) (lf 8781541976481743814682) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 47830836387863) (lf 9371765730346996776988) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 9372081032898448162936) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9076707888363561631756) (lf 16711884953) (lf 16711884953)) (node (lf 69277555056698) (lf 9002956955159259398182) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 999887088878043278) (lf 9371864810638310735902) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15302557896) (lf 1071945231933227028) (lf 15302557896) (lf 15302557896)) (node (lf 14967070935) (lf 9224263827654508593166) (lf 14967070935) (lf 14967070935)) (lf 3440913)) (node (node (lf 475182) (lf 9298086849239174463532) (lf 475182) (lf 475182)) (node (lf 1695823) (lf 1044925284308811812) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1044919782924828694) (lf 16846282987) (lf 16846282987)) (lf 3506545))) (node (node (node (lf 927828394321764490) (lf 9297870665461944008728) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9002857885867424645268) (lf 9298239987019668127816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 9002650696090946486284) (lf 16443416725) (lf 16443416725)) (node (lf 9298276040563618382004) (lf 9224480007033692536858) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 31887850700827) (lf 8043735265026314502172) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091037) (lf 738667307118895116) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 7305577264003856629774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 8560235114981610897478) (lf 2072701) (lf 2072701))) (node (node (lf 2953117733) (lf 9297933724652820332584) (lf 2953117733) (lf 2953117733)) (node (lf 12101532535098593321030) (lf 141300800765974) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 106390194915959185433296928) (lf 738671705165316116) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408159)) (node (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1157536166049300518) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 945847186716147734) (lf 69826438094895) (lf 69826438094895)) (lf 3359103)))) (node (node (node (node (lf 13423149200) (lf 8043483056850111528976) (lf 13423149200) (lf 13423149200)) (node (lf 3288719401) (lf 9372080992216517935150) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 1098987171535028294) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 1098993765584617494) (lf 1974385) (lf 1974385))) (node (node (lf 1220755) (lf 7895918118056491204636) (lf 1220755) (lf 1220755)) (node (lf 3825541145) (lf 9371927887421373104206) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 8781343810401557757964) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 9076707901557701165092) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 33537051025421) (lf 9371720695450234617886) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 1157516373229092878) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 7748326143371455447054) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 9076870056433054236754) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12215238823) (lf 9372026945722454507560) (lf 12215238823) (lf 12215238823)) (node (lf 6040420427) (lf 909815645750247450) (lf 6040420427) (lf 6040420427)) (node (lf 16443580645) (lf 7748371182666264117268) (lf 16443580645) (lf 16443580645)) (lf 3522881))) (node (node (node (lf 41784394776589) (lf 9371765723749927010320) (lf 41784394776589) (lf 41784394776589)) (node (lf 16174686377) (lf 9150666024534118629430) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 1157555960211685458) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007283) (lf 9224110711864247484442) (lf 2007283) (lf 2007283))) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341787) (lf 9298276023513268551766) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 9002758782482003574796) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238713) (lf 8560181054193896308774) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915351) (lf 7527109338470707314718) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 141297176461332) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 7748380186566983991310) (lf 14832738461) (lf 14832738461)) (lf 2105599)) (node (node (lf 128105521160359) (lf 8855274919476792344620) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 747687708901818404) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 8560199058696801173524) (lf 132506789388457) (lf 132506789388457)) (lf 3490139))) (node (node (node (lf 1171471) (lf 9372026932528314974224) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9150566947541339553850) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262711230484) (lf 1157560360539963508) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664576213) (lf 9002920919765170602010) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846101) (lf 7822257242551085383708) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 141300800765985) (lf 8389107765) (lf 8389107765)) (node (lf 51133398212635) (lf 9002956940865608237068) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067163867) (lf 9003056034351061729318) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1318945) (lf 9371873817837565493278) (lf 1318945) (lf 1318945)) (node (lf 5839118407) (lf 141297579147286) (lf 5839118407) (lf 5839118407)) (node (lf 14967038159) (lf 9002920913168100835342) (lf 14967038159) (lf 14967038159)) (lf 3408153)) (node (node (lf 368677) (lf 8855401020266358947884) (lf 368677) (lf 368677)) (node (lf 61028197556295) (lf 1098968476816801825) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389533773) (lf 1125984577425457174) (lf 8389533773) (lf 8389533773)) (lf 3424633))) (node (node (node (lf 1187857) (lf 8855211858086892765208) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9372081006510169096264) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 6124985642184786214924) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769739) (lf 8855419025868775440412) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341883) (lf 891801246301208588) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 8781316789903305113614) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615677) (lf 9224317901636362715206) (lf 8389615677) (lf 8389615677))) (node (node (lf 125905692598437) (lf 9371765736944066543656) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012103) (lf 141302814277654) (lf 15638012103) (lf 15638012103)) (node (lf 2105567) (lf 945837291111366676) (lf 2105567) (lf 2105567)) (lf 3457321)) (node (node (lf 7449468967) (lf 9297996778346138517550) (lf 7449468967) (lf 7449468967)) (node (lf 131406606491847) (lf 1157552658723962918) (lf 131406606491847) (lf 131406606491847)) (node (lf 69276682272814) (lf 1107976775717404694) (lf 69276682272814) (lf 69276682272814)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p31970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3944bfc76b0fda1d7a46bc74b0fa522060228002907f0d0c19c80030f5205f400f804503e11ea61a1833903d91e0e3a287430b9e00642e6467d8396175233bc7d50f49052e33e85990ced030e3a287410e7e29145208f350e7e1d145208741148a400c39f87431486030c44082a302ca26e451c84bf0e8a290420c87830066014c02888d7107e08b47ff87550eae1d643a387490e961dac3b0879b0f92052c07147838e7e1d0c5218741148a28f43288a21018622041518745148226e451c85ad097e10641a1833903ea05c40be837912fe1ea411581af0e9e1e0a51ec73f0e86290c061888105461d1452089b9147216b425f84190e6a28ee35b893b8fc61d2c3d28378818728f439f874514821d0c52189b9147216b425f8741148a1cd41a183391476402480380a9018a030c51088d705be0a7435b893b0fba07d43a381711fa1402651e873f0e86290c3a08a450ca22884062900694771cfc3a28a410e823cd4522493b80661cfc3a28a410e86290c4dc8a390b5a12fc3a08a451276177c41f80511475401e2c68345067e03aa51ec73f0e8a29043a18a43137228e42d68741148a28f43278fed86ae3eac2d28c4a9ee300a4001493b8e821cfc52282e30a5a1d14520841d045a059c3a18a430e6a0d1435b87dd0fbe1d1c3a4876b0eae1f1c09380870aee03b40a1805f020a24ea4dcc73f0e8a29043a08a4520061cfc3a28a410e86290c4dc85af12fe005c41f8019110240248038f711fd9402e09a9005805e000a7b8c73f0e8a290420e87431486130c0b28741148a00cc04587550eae1d643a387490e961dac3b0879b0f92038c0a588d700a63cd20a5c7410e7e291439a857f068a0cc429682e30aee049c193814b01da3dc24dcd00b200a26e2805c73f0e86402452149b98e7e1d0c5218a3d09761d04522864f0e6a1adc3f1874b0efe1f7c3a487570e8a29042ef8a3b0bc226e41a18339200e3ffc0fa834b072a05c462581af0cfa05f44bf4fff8066014441f81671ffd402615082a312fe00644405007845608b44bf8017107d401639f874514821d0452283492007177c51d5001845a3ffe20e808a9ffb1f743f5c7ed0fd53fee32784bb0a4a1adc7fcc45d1f661f727fbc63d0b391d9e3a7876696b72d6c3528b549feb1b445dd4ff381460b4a7f8c0a300053fbe2c38345067204dc04e81349fdb1cfc3a28a410e8229141a183390bc207c44dc4feb814a000a7f1c6471fc53fa632482d1014609527f3c5991e853f9661483df18b93cfe2d3863f1e7d3f8e3a0873f0dd614341244fe1814a3f7e01580029fbb096c0bd4fdb83b2074a7ecc73f0aca1652459c8b305b60b5c46148b391660b8447444b58e7612d42a185769f7b15fc39f8fbc820b0cc42bf815a8203041408080029faf009c02c4fd38aee3f4c38f4fd58aee1c8c7e9c7f70f853f463c4825e9f9f168c0c44fcd845e07c27e5c027000504462668478821f0444000810e9f7f10842ac8fc51f7e16541d184cd06b118de3a2842d0c6d3f262bf8581068d3f1e3a286369f8b14bc29883589f871e5c1934fc18c4217f27dfc4211f7e16527d8cfb1064d3efe1be84069f7b101c20585d90c2d3eee32282529f731fdc3b44fb78e9e1f3a7dac7490fbd3ece3f687ae8f971d343e585769f631e543fbc7f90fed3ebe75584ef1d413eb626986c69f5716841ab4fa9859e1924144824e9f4f0b3c1448fa58c9209527d1c5cb0d913e8657d8af9068d2fa65f48beb068d3e7e320859c82ab05a40aa4f9d8a7a1c427cdc26d01913e6614483469f2f07a40f383469f2b1924242c5a90b3911fe242847f0aed3e4e39286a08f1b1fe43c64f91814e027c6cf4f8f8bae1672391c7370e453e3639c852d064e04a43cb8f8b8fda1daa7c4c73d0c560c9c3e987d50f353e1e39c873d0bd13e16234844c9f07169c2ce4f818c8a16727bfc09f00053df6322869e990b029c04f8c849e771d143a0873f155217cc5514a038e823cec5014f7b8b0e15fc05380a30a293de61eb83a09eeb1d143a18f748493003c12485d70e821cfc32486eb09b206343a283430662185430b83d704260ff420183a118213dde1f083a0947f1d143a185b10b6628fa7bac5b10b662ae27b9c7450e7e18527b8c15912753cd62f089b88493092479a8f6f8c92167279ac2490e821cfc2cc86ed057216a479a4f6d879a0d6205fc0bf00053dae08c80f89ed311ec21e4f67834216da7b2c65508753d8e1bf85cc9ec307fc0e94f5f8d0210f27aec3ab00053d6e0d281789eb3003c6084f5798b20f7c6124f55878a0e7a7a9c11901653d4601280789e970efc1cf4f3f8e861d0413786749e7b0f7c1d04f3b8e8a1d0479f8f3a84931d0439f859b0bb609243778f3d0b0e15fc28984d9031a0cc41a18215073e0f147a581ff03fa2c1c5978f4f804a3d3605380029e973cfc0e94f498e861cfc24f869a9e8f009404680789e8b09e47a1c0a704a93d065918f3116013cfe3a287410bc6179450c4f3d8b0e15fc289859b0b2e30cc0ff81d303b2077c5e680a704aa061c13c81a103293cee4d885df1359092615c8f270572165c0eb81d51e6a07f40ec81e3165e2c1c012818b0492000a79cc3c51e6f04640204f359e4e0754799c1df17b93cc601280029e5f129434d4f2d8bc617945634f2b8016003c5b94f2983fe2e0a793c1ff03ad) (ReplayFast.packedGroup 6 0x25bc01982810186090c5af80ef14cd1a0e053824520521a0c061498d8e7e1d147e8896f0356221c4c68ffb000609148138b869ff71cfc3a28fd112de00940138b33176604ec5c3498d933e105c0258ffb0e7e1d147e8896f0356221c3a08ad50e862b4c2c68587068a0ce43278aad08f2029c00180270266241c5ad80ef01e2299c5648243087e030c4c68abc96b72eac3528bb68ed72d6c5ac44178e861cfc14686450d39012e39f87430e8a2b4c0d588870546130c0b280330e822b54054809f205a000c072875f0ec21d1c3a4876b0eae404448380490086012c4f8885f04ba089c20b808a9ff7267c39f87430e8a2b4c0d588870546130c019874115aa0cfc19c85ab147a40c413b9025015240b4001802700523fec55680c7120e0b8c8034ffb8e821cfc3a28ad50e862b4c39a85870afe193c7fd8bb3186a10cc2778513159140c64cf859f110940be0f6805c8eff1f543bf500782ca401a816c7410e7e1d1456a852d0a4a241c0638aac8d071cfc3a1874515a616342bf8b89094e1a0a815c7430e82119c31e8672a0471f843b04fd19436000c2bf83450662028c0ac4f2b813a000a4bfc9070a5a02ac808897f01c11e663cc832694370d140128fd081fb161c1a2833901fa04ca4cfc73f0e8a06ac4438a1b1e56408c001809f0e822b543a18ad30b0e0d1419c9029145e19444cf8b590156028c0998906933f06ac50d873f0e8a221c7959023000640a43a18741133e169433a499f8e8a1cfc2c6857f067e0cc431c863d0522129c4cf50298e8a1cfc2bf83450662091405180c302b203544b7502781aa030a812c33f0672027c13b50238e821cfc3a28ad50b0e15fc19c8331004a009c0148b1f04920b4c28b8b3b14ce1b445644f2b94361cfc3a281ab110e15fc1a2833100be05744b780d50276030c7958003004e40745cb4f2b8e8a1cfc2c383450672091404f80a3145e04cc5a180ab120d3ca62d085cc94373cac5b587450e7e4074588902314363ca4201861aa0472dac80e8b1106860cc410a90218806407e1c08366a03b1d1439f83430662017c0fe821314353cae7958b6a95cb1d1439f85911f7a186a53cc16501ca022c510c7610fc21d5a4cfcabd01b2030a3cbc7410e7e1d1456a874315a6193c3288aad018a28ba14bc20318050a063a0873f0e8a2b54171852d02c61cd42c3857f06060a0409387690ee21d4c3a687750fe6053438285490d96145c564428186061cfc3a1874515a60a5c3a08ad505c614b439a85870afe03c456485170d96092438282810fd21e2e3fc878a835700cc0d58003068a0cfc2c680eb01521d0439f874515aa1d0c56987350b0e15fc198809d014202e405b80b502b22ab4517814b120e25bc292864f05be2b948088bb30ee203c43a68ac90fe61dee28a86cb0e0906ae1a2833f0b1a03ac05487410e7e1d1456a857f066200940ae896f03561d56483822580960124510825c8357058401280330e821cfc3a28ad50e862b4c39a8343066214b417190110ed61d1c3bd87970eaa27c453c899f05420894193830706060bf450d80c314ce084c0c68243035605cc5174a798e7e1d1400c801314f2217c113901c8eab1d0439f874515aa14b40b0803320221dac3a38755004a0d0c19c8331008a013442f825d082e022c11082291436267c10981b503d9407620d81630eaa022a80dc7cd0ec940660168002a02f1d1439f82110c2d405660c8c3107be3122809c09d1fbd40461718128951f0284225498b8e8a1cfc4c585ad151d262e3a2873f131629e2807d00d0f85402e2c383450672402c065474b8e961d62806c7f90ee940262c6857f01421292803c0e512fe04a2801c2790d193ffe3a1873f0c721a6c23d84389483097479f8a409fa3009c0824a418f5228963a287410e7e28945208ad49e6b1d0c3a0863f04e219d2549c4ed08792a3e2d9899e949b169c0c4498b8b5e262a341c683157929062f189f6944b1d1439f85df144317944f84a058e861d0405e80bb0295263606a8683171123ce1ca8354910b1d143a181c10b9d1d3e3a7875c909f04ec595425d84ba1ea479a425d8e7e1d0454a8745151e290479f884f030628e43a1873f15261d14547825d131a16bc3a08a95110a23cc37c8c51144228145128a438bae3dba512c3430662085410c8025033a09140014a218e861cfc5498745151e09744c685af03ee3dbc2eb8c4903fe066c5ff495785720752479c743109e060c3a2825d0b9d221642781830e861cfc5498745151e0974510484f8e861cfc5498745151e09744c685af0e822a5451281890ca2169c2d18c4a84bb1cfc3a08a950e8a2a3c12e85e113a605fc1aa425d8e7e1d0454a8745151e290c39f8019110a005c427874315261d0454a86510e861cfc549829d0e822a5416f8a3902e2161c1a283391fa202a405588f30266009c4ab87470f1209724abc7430e7e2a4c14e8741152a0b7c3a28a8f045a059c39a8797064e04040018a4d01fa0bf44ab4fd18e861cfc54984c3053a1d0454a82df0e8a2a3c20e822d02ce28e401981710e6a15fc1a2833104be1e243a387550ebe1e5c04380e1064e017c0a3815d12ad3cd639f8745151e1d045208a94948728940be8a418bc2274a51ec5a30e8a1d0c0db85ce94730ce41a1873f0e8a2a3c3a08a950bc207c44e94a21931a16bc2e78c4a9373)) (q (ReplayFast.packedGroup 6 0x11fe39f874112161d0439f874315ae11fc15082a3134a0064444447f87021ebc12f864d0e821cfc3a18ad700961cd42c6857f0d622224261847f0b5e269400b8863045a10743b286b30cfe128c561848f152a0d2455780ad16a227c45a5448f82c614ac01b808b0eba1d643d087d50f9e1d8c2bb848f01c51d96025841d045a1d0439f874315ae130c0b187df0fca1f843e687570eca022c0728037015a2a541a48aae88ff1d0439f874315ae1ac444484c307021ebc0b1825f0c9a012c39a858d0afe2d5461e86b7015a1f7c3f28aaf0fc21f341a487c70eca2a5407184150a5611fc2528ac28d630e043d781630b4a19343a0873f0e862b5c0258735002a006443189a5045a10742d78c3d183227c462686b10c721f7c33987e106921d5c54a8037011527c63a0873f0b1a15fc33f848709462b0a4dcc4190b5a12fc51d499f826626360138fea930b1d0439f804b0bc62a524bfc0271fe1241e61e8b7f09122b0a482c63911d7167c2ce488780ca25ca42fc1df17b120f60ef8b908fdf009c79547e980961d0439f85e1006a242a3d8c38106a91ebe2d2902a8ee31f343b84797870200823c4c5a50b39117e22f890511d603d4454445f88be253c0788a628ef72ebc3108baa8eeb2c145d5811916a91db63a0873f0c761bba3aac0f517751d4e19f80eb00391d361c0801e8e93012c3a1873f14d616bc4c2445f81e603bc4b543ab858a075201dc3ab104e00ec41e43ab806e00e446240c387020072025c3390096161c1a2873f0e8a030c4838225826a3fbc3a980028187030c02585910b0e1dd41ea8a388187030c0d5c02f1fe1030e0d587450e821cfc2bf8345066205644b78225159203c41d5888701aa030c22f80ab145e1d245dd85db04861bc23a4c7410e7e1d1456a86d10486299a22fc73f0e861d1456982a309861d0456a82e30a5a058c4dc812487571cfc3a283310afe0d140ac896f01e2163419f80eb0f2e2ecc12fc5a51e6908963a0873f0e8a2b54171852d02c616341a2833f044a0eac44380eb01521e5c0928bb30ee21d343f9825e8757089439f8745066215fc0d5834502b225bc3a08ad50e862b4c2c6858701ae035455e80c30756117c556843f0a2a129c2ed86970dd9117e3a1874108a2193c0568bb3168609c40a543ab83561cfc3a283310afe0d140ac896f01ae1d0c56984c3044a13643a08ad505c614b40b18755155a193c05681250eda1d2421e87b108b9089639f8745066215fc1a2815912de0ce40778a67044a2ab422f8887015a0eaa22fc7450e7e089455683310afe0d140ac896f01de299c2c6833f067203ac05483ab88be1b2c16942258e7e1d14198857f068a05644b780ef14ce163419f8755110e03ac39f8745066215fc0d5834502b225bc0778a670eaa221c09d8797044a00b41d58a411665089611280028eab1cfc3a283310afe06ac1a2815912de1d0456a874315a61cd42c6858709860a8c06b80d5157a030c21f84a70a2a19fc36587550ca2090c517475585c614b43828ffd0d65089639f8745066215fc0d5834502b225bc077822514cd117e3a0873f0e8a2b54171852d0e862b4c39a864f09761c143f787490f62117a112c7450e7e16341a2833f0496027c06180eb04491d1e19c83310bb60b4a12fc2e30a5a1cd42c3857f0c9a1694815877a844b035444341ab844a1cfc3a2804b06720d0c0d581f513e207945b141ab84be06ac3a387af0e821cfc3a28ad50a5a1d0c569878906922ab432784bb0eaa117a3c4c25d0eeb012c1a1833903e228923aac0ad0ea9097e12f875f8b520d5a3a9c5910b0e0d0c19c802f03e20f54341ca2504b9097e39f874504be1d4c3418a2f01561d564438345067e02a42c680ea8ea71d1439f874315a6262c2ea8b7e8d07097c054873f0e8a06040be81b513e21d4c79f858d0b0e11e41aa80a70d06000a3a9c73f0e8a012c2c883450686026c42f803515fa40745774683809616442c3802d07a9097e0b881ab0e8e1e243a0873f0e8a2b54171874315a6097c517826d167d097e328829d04bd06ae39f874502c61d0c569875f0356221c26182a301c506ae39f8745035628bc2c68345067e03ac3cb8271170d0a062c68345067e02e407541ab8e7e1d0c3a28ad30ebe06ac443858d068a0cfc07587410e7e1d1456a874315a6194412b8b8708ee052a112c04b15e506ae14e8163098602ac070404b8e821cfc3a28ad50e862b4c01981ab110e059426182a3009628bc140897f05021cfc3a28fd112de06ac44381650b0e0d1419c8225026603b401381010d06000c53387e902060bf43a98ac90eea15240a6422585021d0439f874515aa1d0c569804b145e19441128003140a2e1a341c7410e7e1d1456a874315a6012c517865105be1cd401381010006299c0818ac90a421b4438242258e821cfc3a2822515a90a063a2873f0356221c7e8896f01ae2af43a08ad5009628bc4cf858d0afe105c25380a7000600940138755022e02ac0648b4302762c32025c73f0e8a3f444b7899f0e862b4c0d588870546130c019874115aa16342c3857f068a0ce40258417131a18fc3418003004e04cc483852d05c6401c0568aad0502035c06a8abd0186129c21f824315921bbc53380f11fe90a0639f87450672012c2c383450356221c4cf8417131a1a0c00180270266241c014864d1fa2) (ReplayFast.packedGroup 6 0x2a540018863111210540b382a3098602243ae87590f421f543e7876301ca02a423c844108862b0c567851f09690116009805f0e821cfc3a18ad700960d142c38339004a00ac09a890b02c6051c2d685af14fe269400b822b0032218c444841d0546130c04487590faa1d8c07280ad015601145578a31069205f434141478e821cfc2c38013004a0ce41a2802b026a242c0008343160a1dd41128469019e09b45ec81eb028d0896009802d186200ac5d587410e7e161c2bf8c3d0a26123a10dc3d506a5052600987410e7e1d0c56b804b0e6a0d142c3857f06720d6c1c08a7f083216b425f837315c21e8c3d287e10faa1f1c3d981491e62000c582802b005a2eac09a8c3112161dd409081190aee13a45678513086611a422d8aae8293012c3a0873f0e862b5c1c08a7f0b5a097c2c68587014e027c3b084790ebd051e0ee89f681831d143a1837f1e51004e009821b1371004e112821b00260d6c3a0873f0e862b5c0258a7f083216b425f83770f4a1f543b1875b15c21d8405480c111120a8c07240c18e7e1d040a38a310436012c3a18ad714fe16b43ad876115c2106425f801306b60ddc3d187e10f8e1cd41a2857f06620314060815d16fe2abc48589730292149c2bb414780961d0439f874315ae29fc2d6875b04361d840548ae104be312c5ec8419097e004c1ad83770f4a1f543b187a70f9a1e7439a83450b2215fc1a18331053a194c12c80e5155e222405c800302ba2dfc2958973028e026c193822d10c51d8612f8c4b17b21d0439f833f0672213a3adc7430e8a3ca23a9cb3316561a9459b421b844a086a33ec2a1035d086e009835b0e821cfc3a18ad700961cd41a1833114fe10642d684bf06ee1e9c3e687d70cfa2cac3a98863003e08b40da862b17fe17bc102821a8ea71d4c1a285910686026c2d4875f06aa011c02880bf031519f63a287430cf91d4e009825f0e821cfc1a285910b1a161c1a1875310c6026c1c085a90ebe0d5423c80471e991d4e0098381068a01fc2c68752844b0e0400941238c863d2207fc3cd0052015a009c7410e7e1d0c56b804b068a16342c3857f06720cc400985ad0b5e29fc4d2822b0032005c444886302ca0a8c261841d01fe022c53c875b0eba1d6405487cd0f421f543ce87cf0ec6038c0ae897301ae2b0c2528123133e02a412f87410e7e0cfc19c890b015a02ac5578a31069209dc0be805c82471d0439f857f06620d140ae897301521cd42c3833915de04dc0a3814912160c9c091857681ff1cfc3a0804b0e862b5c00985ad14fe16bc4d2801710c6006444483450b0e0ce401980ff044a02a409b890b006a02ac4fb817d1461089601987410e7e1d0c56b825f044a242c3f4803713ee2a540be834914621f4c557865316b108961a285870672089207fc03300961cfc3a0874315ae004c2d68a7f0b5e269400b8863083a006444484c3054605942c885ab0456097c1a285870afe0d0c19f8339039a011407287610fc21d5c044876b0f061f4c81280030196402c09a840701fe221c55447d3819a3fbc068478380661d0439f834306720d243c1476b84be1d0439f874315ae105c3b5404584be1d0439f83450b0e0cfc19c80a9026e09dc48580ab1461004e009839500891e0e0fa8a95007227da022c0130456012c3a0873f0e6a0d142c8857f06862cac60c80450f0618ac20e840f082a218c5548a9501360f3420347838e821cfc3e987d50fbe1e0c444484f96aa09dc12d8a308f070d142c6833f0f0603aa3efc7630fc62b8460c87410e7e1d0c56b87350b1a15fc15184c30d6a038c33f8491130908ae02587410e7e08ac11689a5002e218a022c7410e7e16442bf85ef07ce102c55440138e821cfc53f83450afe0cc40ae89730026222402287df16fd011639f87410026222453f87450e8617540e081cb109e00740228002909f1d0439f857f06620d140ae897304be409404f8a31109e24ec3ef8b62909f097c2c6857f170e029c252884e92771d0439f857f06620d140ae897304b61f7c59f40458b220d0c1a2809b0e821cfc02240138e821cfc2bf8331068a05744b987450e86163419f80eb0f0617540e081cb0026218c49d89b996361d0439f87a903be27da49dc7410e7e0d0c19880630426287a427c7430e821cfc19f83311586037452282910c8a1a6a3c1c7410e7e15fc198834502ba25cc2c88b2b18322dfc09d8bab013a000c01787828fbf1d0439f874315ae12fc02585ad08321cd42c6857f0546035c56184ab0cfe24ec35a421b8436287a3c1cc31080e0f8455446b18f9a1d6a23fc22d083a021a12fc47f0b56169412f864d0e821cfc3a18ad70e8a1cd41a2858706721ac44f8813712161e0c44482a309861adc3ef87e10eae26e40b1804b0e821cfc1a1833910c6006c116841d0396213a3c1c47f0b4a1e0a4f8c47f0b4a1d0439f89f10f0622224f8c03308fe16ac32687410e7e1d0c56b804b0e6a059415184c30d6e1f7c3f0875713e2400443149f18e8611fc35885a50e8a26e600b85ce930b12ac561484f811600d40fa89f68ecb18e434d46b18e8611fc2d287450b9911fe19c825f0b0e0d1423f813712fe04ca295c7410e7e286c013802512e6213c5d54045808a011c4c289f688ff1cfc3a0825f0c9a1d0c56b804b0e6a0d142c6833f08fe29fc4dc82a301d62222247c4ef159d))) (q (q (ReplayFast.packedGroup 6 0x192412980a306d6373c5a1c3d714e313bc1d04a5b84ae05ea3fcc17b0fdb095c12947e189de10f23eac68d087a1c4c26c86f48f9f058c7c647cd8bde29c23e4c02f14b51d7625e875c8f8f058c80847a18e863e8a35bc73b0d6d1ad639d86b4824f058c093412582c60492094c16302511c7e39b871e8e431cdc390471b8e6e1c6a38ec7370e3902160b380848d671cec359408b82ce022a043c167010d03960b280e481c3059407040e382ca038a382c7390e091e4e3d087928f0f1e843c347738f421dca3dfc7cd0f7d1de63e687788f571f543d547b58fc21ed23d1c7e10f451eee3f687ba8f1f1fb43c740118ff200423dcc7f90f7115de3e785768f8b1f242bb47c38f8e15da3cec7c50aed1e6e3e18576864f1e7419347518f360c9a008c751002105360b0814c829f05840a7408982ce02220a8c16102a11d6639f8758967f1d0c7d6475b82de1d6a295c16f0a55051e0b68146961b0b9c7e6447f82ce11fa57ec7411f392bce3f48f3a826705ac099409b82de026a098c16b026104be0b5812e826b05ac09a415d82d205720acc16902b118d63a286348c671d1431946318e8a18c2317c7450c5d03ae0b680ea8e231d0438846c98e861b22399c73f0e651b1e3a186c68d8b1d0c36246c38e861b0a360c7430d81055e0b4815682b705a40ad47318e7e1cc2397c73f0e5d1cb639f872c8e1f1d04387470d8e821c32385c7410e15097e0b6825e8efb1f843be4aef8dee1bca570c61f07ae18623cfc3270aee3edc3cf4ad789163782569c68d087a1c4c26c8aae959f077c0e947958f2a0c9a561c3270f421e7a560c00b1bcd2af6012808d00b12ade0058dea956b122c6f54aaf8bae1bc437b85e91553187c30b4aa7801e06540038e8d034234c454ec08d0e992a6e201836a9533023403b419183be074c0c88176952b0694544c1df02ed2a1e27683a0950707fc6a0421d8c423afa10bc217065a087253fcb8d000a2cea3e8c7d10f0b1fe43c24a7d801a0024588498b8e861cfc2c6857f131529d60048b3a94e713641d04a71932a0f7c5934a6f8df2312a536cc1d184a30646148a6b0e2a012a4c5c6451e5d1a16342898a94d7188460e49898d4a1a2a4c3c745130e26242d985af14d926263a28743154216c453746858d0a262252dc50b077925e63a0873f0a121baa342c68512f1143e2878248932f265c62c49878e8a1d0c4c34a598a1e1baa529cc2914b231924caca5b14a6307214bc1fd052d26263a189951311299e0ef81d494b70f941f38c1094b3121c6224997983a121c61f49958e8626547ba899694a70f846194989932a29cc2d7898893371d0c39f804b159a16bc4cd4a5198ca1a946304a458b0e15fc28b80a50a212906606800b171928fe3a2874100962b1c3678a5c9477136421e4a398df21b6251bc7410e7e2a6c54e86cd153126163a0873f130a24ec52d86cd14b128d638a86da946313cc1d049858e821cfc4c28a56943713c421e4a0f93e2286c61249f1941e27c2505caa7141617cc5504a2f83ba075250fc7430e7e012c56085ad14e9286e60a848b16e5283e243849116f526563a28994940f07dc0eb4a05986240541d049f787ae07dc30d495f8e8a1d0c3a0895e93e3310c2448b88934730640068b7e932b26547ba8a7093171d0c39f804b1316268c2d88a7c935326a461449c789e226e6244843c935300345c649918be6075a4bec7e90e8a1cfc52885f314a525ee243843c92f31d143a18979147e28d42d78a3692f31d143a1897b12fa16b44bc498f93fa1b3c50c4987931e26442d6898693471d0c39f898b1345269638a85fe932f16b44cb499f98be1ebc6214985956a1b3c55b495f95a226742d98a7692771b4c36880128fbf0b140eb47a5801e30321a2c9ad0be226a2082c1fd03a501ae1a1805f066208641cb85870afe0ce416985170f4a01ac4fc8a4f04061f7a035c3970b0e15fc28b834500be04141f287df128e01ac4fd47a5872e161c2bf8517068a017c08287410e7e1f4c10183e50f4a283c5068a070d9e1d52491c6cd1381242e1df839c920f3d645fb48f383c62c1a444c3c5160d221e4de86cf13d1213e1e28b0a8fd317dc2fa804a8fbf2ebc2798c5c8fa72ebc1628c5c8f6706d460147a780ca019c49247a58e8a1cfc4af895b0be6248a3c1c4f3073d1dd65448a870bc2272a3b5c25d0e8a1d0454087618be2271c2f08a828ebb058c056829f01c9197e32f866d0b391d6e11c809a8eb3156c39940e781ce0332341c4270a621652315c73d0c5514ae217809a896b1d0415886670d8904de0b58136891f08e40f8445b8c8a1056053844e86ef1684479425f8552051a12cc5790afa0f52115c4c70abe10842ca42258aee403c0a841498c7a0284235844c828f132c0754045804a3dfa009c013072a1d6c009c01300be1d0439f874315ae012c1a28587067201140a38aaf097605242d685af14fe269400b80190456000c431888902ce107404482a30eb21f543b180e5015202b448580a30265052602281490e821cfc60c822516aa096400142258e7e1d040a38aaf04be312c02284591e9a30f20a3c149028e08940228002844b30643a0873f044a2d5412cc0a12012241a112c25f0b1a161c05480a708f1051e022801300be097c3a0873f0e862b5c025858d0b0e16b42d78a7f134a0d2400b822b0032) (ReplayFast.packedGroup 6 0xdb41b0421d83be074c1499083052610cc33f83bf087211441ac83530b4a0db41c78393210a18bc25486c11d7e087476186a5157142161ef8360a10341fc83681df03a60a4c8409083873a17d42f55081877e10e4228901c95df077c577507f8916121c7cb8df2a0fb0e2c1b347798ef20c9a13ec47b155a1f5213dc27d04f61e7a83dc5d703be2b8483cc3bf06ed1eae1f487ab0f8941de73c9075801a3782839c399087941b61bf836707ae168483650718ba2173415a906f89921b12836c39d20d70efc8288350820b0414834c5d7206719241804aad86fe0da2180c5a10b3904162f78293020a192454a85d720be0c043f08789155a38ec352868b04fe3732180ca951f2e1f52082c1050bae40cc3f0830120cf003c72a505794b63cd2082c5d70c92167482f85a5020a1f8482b505f83c60f14577caef20bb13641cf5057860238dc7358c9d03be3f740e98d9103fa027c7988d20820b11ec245836b07ae100c1d084ef20ae38dc69081df0209415e79a8de904ae41360ef817a9e471a2c3438737060a3f44390476d886a3c8c79d904d0eda419482e86cb20ad2bbe0ea85ed05722bba82bc5a920ae417a832c48709163822629c6a50d561ab4629879e8edb1db482e9063873a41861eb901ea0bf18a40e981d503ee067c13c85ed0adf0b6c2b7505d877e41447ce476d88f6122c1b583d7073a3d24713848b08f60dac1eb839d2086074c1b481f7033641740d883bf1f3a0df41bd84730ed941761d084ef1bb1410e2d481d920ba06840c3476d87ae0e8426c81d505721db48218b810b29410e1eb83a109b20ae43b68581208540f6345903d04f206840ce505d877e178c1aa836d0b713d262d483bf1f3a0d54228836d1e91416e0da8184a0b31a9432d4f9788f63cae1c0836884e709bc1398fa91f2e062a791c435209a416c3f08e6920b23c8c795905d036233940cd81e32011416e2458e249e571f847348f231e56416a82ec7ef20b93cae0158f2b20bb403c6e3505ba0a6086418a81b5033941662d39055a0aa415e0ec904aa0ab4024829c1b5033541462288438a09f0b2c129504d9f2a10d2825c1b5030d41262eb8788a08f13bc1cf427384e606cc52650458b52062a821cfe91e6a0a141448267068d410626b80cc8fbb1f743f58704a07f082c5f0c1b103352b4e1e98358886b10d45f08ad2a06b3a3c7dbc00d1bd52f868188be103c632bc55a87e112fe38e25f0d03117b62f740e981f7033e066c13c82a7156a1f843458e390d4a3ad479a828904d606e41a34ad3a0623ab23eac4870916378a21ad0352062175c21a87e115a6076c0f08fb703ee075c3ea8279033a068481e86a517c2078c556503d8d0e16dc389861f0bc640ee79486148fab0ae4346868b05fe1a9421e84e30fa93ede0cf819b04f21a34389861d0c2e28962118a2495a710d45694be18f1238ea56ac68b04f206740d085bb0b6e0db42f1878f9e520d9a2b7c68d0d161cdc17f86ad058e1e343c787950ff615bc39047d58d961a3434587d50e6e1c84356863b10062f7c5614aad81463edc81d4a25847e3f1a21ad031090e122c6f1848b08f640c42eb836906d60db41eb83ef07fe0e841ce8435207a07642f185e50b6a16e43528681034228940cd86130c162ab456a84cd0a72197c5f08594a07b175c0ea81d3057207dc0cf8b5904f21c4c34486a50f1237b281dc7891f9632c2801c713200540e634485b70e262aa281ad031206a38dc27787e1074211ec24383d706d63a32569c1d503a60ae40fb8ad3206f09e40cf50358bae40c481b81e3195a1fbc6d09035087211643c48eaea06f40c40ea81d3057207dc5ac819f0e2609e43469035891637a2819c4870916381a818c1df1fdd40b60d08176a0571f84814c3a108f63e32813c4ef1ef33de41b347ed82f60ae43f6501d87020d4a80ac21103354046201836695c3074c1ce85eb03ee2b82807c4590871402e0cf900983ee074a803c36d20030f5c1b34ffd8c761c1c3794ffb877e3fd622883529fdf05dc601c1d316e706840fb819a8f1318ec3c4429396e60a4c6018f951e7639227cac5d71f293fae17381f09f9b390479dc4ef0b523dfa314c62903b617aa601c0ed1e763f346018f3504f209bc34586a51dc53f463e588009f9b3cec2eb83018c920c027dbc6a50d1609e47f44fad84de3cd27d1c6870b6a1c4c30f86149f3b16a41ac4f3b89163cec6fd4f8d87ae0daa79dc48b0bae2d446fe8f350d4a3cec12b865b086a0e7a79dc3bf0b520d641aa845106da3cea7c1c1e3078a17b27bfc39f08763dd61df8f5988a20d627a4c6a51e77195c2ef85b485270a4c7408f3b1c5e13bc3f083a108f6121c1eb836b1cf13cee32485d705a23fa413c8ad70fa93ca61eb839c96e70a4c73f8f291e6a391c5b987e09e6b192416880a304a53ca6137826d1dbe36b422c8b73087130361b0839d17130db45bdc3bf06a92dce2458df896a318ec7c14b4b878a0e72180c2d11fd209e43ea42938d96077c5a8827903a607547c38b4b0fc22dcc5c4817b06020a4c5bd4c039fd239225c4cfe917252dee16a82c70f1a1e540d3817696e73fa47234b4b890e122c6f9847b16952d460ef81d303aa07dc15c8b510fc22b4c724864901461fe25acc5d7155e18745aac4d91ef12d46243848b1be6122c23d81df03aa2d2e0bd82b904ae)) (q (ReplayFast.packedGroup 6 0x74c0fe81d50572191c33f87ef0b2e2bbc1df85ed0dee1bbc56a84470ac2087c1ab4aef86b22b562348467155f003c6db8fdd1e111fbe0ef81d303ee075415c8647072e2bbc37a86f3077e1fbc557846308ce1c4419482f705ea1ccc2b085690d7e000403e805b18e92abe2238561043e0d4a3f7c5650e66101419485850c5b1e24388419383be074c0ea82b90c8e175c57783bf0bae3f8c0fb819309b20e841eb862d0c311e1e1aa8359099a0e3c54a816d068205bc19e81cd003518b63c3835308c218b47e3834115291e1e31b842d06820e4c54a419383ee2abc38985d70c8e1bcc33f87ef0f0e11ec0c9868c8f0f191c35f84470142118c23084670f0d1fbe78c84c70fdd1206047864717aa077c0e981f709023b040538ad5089a13641cf83a11eee0f141eb8d431e8e32f256ac46908ce2ff254ac4fb0a0616523f7c6470dea3c642b084aa89032f5404781df0bae191c57783bf03a607dc0ea848106aa0d4c2d2846908c611843f7846108c6175c26c850307420f5c7b986190c5a16541a08fc68c5b10c4316801f003a0acc0e647ef8572191c37987878e220cd419981cd01d60082246c341066e05ac0b7902e8903175c32381df03aa074c0fb82b909023dcc30c861d0c3e18dc21687290bd20d0437b86f309f60e4c2ca44818bae07dc33f83d70742136455787291e32087e26384aa811f2f540828ad5011e2a5477b800d1c35023e75e81df03aa074c17d82b91f0e175c1cb8ae1077e0f141e183c11972023c843835506a616642d284511dae195c7ee86f71b561bcc37687ef08ea1ca4289408f97f207dc1b6808f06c21234240821f0f0e15da047c3d707c2186469f8637011e3d4210fc00902ee087c1034bd597822f52848c0a7089942262d0837f06a92f567958bd515aa126c32381df0cfe075415c838106ce0f5c1ce83a1077e13643d883530b2e169423186f50de61c44194873297fb3b8c7ee8dae97ab3cac7cb8bd506ce131c2eb8f7303be07540e982b903ee186430e861f0c6e10b439483410b2a2ff432384fb21221bca5fec4c70cfe129a5eac40307de157c1b183d70bae2f5424a864703be075415c81d3073a0e841df84d90dea1bcc39f87130dee17a4346868717fa07f413f8a951a1d2ff60bb85af17fa1654231835297ab077c0e981f703aa0ae4082839d16b20efc389868717aa421e76986a51dae16941aa506b88ce0d6278cc647088e0d342ce4bd583fa2a546b24ad5820a3b5454a8f188d7f191c22746bd8bae2ad213ec6ab21150416843827d020a15be1ef839c820b421c83587e1020a15bc56a8bd50d7a078c80146bd9c62168465387ef212a3a440e083950ba6008435f86bd01d5421e8358ad5077e1684843506b8ade2b543ea8bd586fe2ab41b383d717aa0e7281bc5cd17c7108c3194bd58b4211ec8354ad58ade09f456a87d517c604145ea839d20da17dc0fb90370d192f8e2b7827d15aa1f540828e250bc62f541df8439087a11441cc85fd03ee066c0d085b906da0d4a5eace8d001a37a256ad06317c6041413e856f1c4a076c0f085e309c642345ea8ad50b4a42225eac4e30bc60f041e18439087a114c1cc85f90bfa1cdc0fb819f04f21a2c35486a517aa1e7a56ac35b086a3abc3558ad49c4b074c0ea81f70572067c13c868d0e2617dc2f9909307412f8e23d836b07ae0e74082847b06d20db41b583d7091609f42b78be30bc617e434085b51bd12f8e23d836906da122c0e981f7033637a40d085b8886b3abc5ef8be3211509f613e81051c4a10d284cc3952131426e83c839ca13311447d550978382066a801c39f03a607542f684d903ee0ae437b819f20061bba84ac7ef201e366a13ec105086a15bc13e509389b21bbc848c6f70bd116e631085b8a0e7082c0dd819a825b04340b5812d0b292ad631d88ea8adf40c408244b989de10ea13dc451087508762f585e703c21c12082c105043a12e42b7827b20e62ad41ce83df211f002c6f1507384f61f52836c6210bf60e7c0eb85e70e26136415c86f70ddd4196228905787020d5a56bc37b06cd09ee13d81ff03ae0ae455a839d073e0f5c26c8ad70c4217c4346827f20fa37a256bc5e70bf61bdc378c7130ddf1bc42cd86ee956b07fc0e985e320e617f213dc47b03fe074c0ed81e303c22ab4241847d156a1cf431086230bc632b45ea839f154e136c13d4ab588f63e342fe456f897215bc0078e8e8adf2ad425c87e1178238e43658ead01463fa47e58279195e078c1e28f8303aa18a42b74ab5956a12e625c87e115ae38961ca90511f5512e60ef84b903a607fc83244b989721f8456b8bc18b420dfc5dec36707ae1f441ce4ad783be074c0ff8a9520ae39a225cc1df03a607fc23d848b155a2a5471243758406074a10ec105043a41dc082821d15ae0d6c1ba906d1cfd0dd60828e8109c62f045de8621211a12e4294908b03b607841ce839f07b6136c1ba44e389c60f8c1d044b98d5616d425c8438a1171884294908d03b607841e1908aa11b080438c85fa8a5318840ea81d30bd217ac17d81fb0a520b6c845c3c106eb1e7c3e286ad0cee0dd42da5081878a420a83fc487091637ca3e8c3bf0f61087683f81df210207540e982fb043a16ac2d087d1210642261df90879eb210e23e8cec1087a421c1ce85eb00120f64111862b0fa2081a843cb7b0732) (ReplayFast.packedGroup 6 0x178c2fe83df07ca34ac55e8ca684fb00fc0488105091a07fc1018e791a52029c1ef827d073910d67a2868c8123418c01f809103a6178c83085fc812300fc04881f7033e09e421a839d07ae17dc1b5847b0d1910d633f8105012200fc0fb819b033e1fe40d0820306b6191c24685ef078a2a0c2d586210b7216dc1b684bf0d4a0d9c1eb83a10bf2136438b844d08ce10d2541c647095e16841bf8aad20fa2d5421f8647089a1afc230846706c6306c25785a1037640da257cd311e6232b2048c03f091a02440e981e3095e0e7483683d720fa39fc6568aa704fe37a2257c03f0122074c0f18105091a17bc2f185fd0bf60f5c1f183e507321cdc55b80a720fa12347988cad091a04147988afb15ee2be401f835b211612bc56b8a82956f085c58b8b1b06ce0dfc1be837b0c5e2a545084a839f1a118c78c4091807e0414323848d03ee07fc1018d2917862efc053827d073a0e7c84183d709b2078c2268ca508c611847a880911e3109f61e28f3119490416246810504fa1e3e74586f1801a379a13ec03f091a04141ad8bcf17a209f45e08ea30c4241b42fe83d707c60d9c845836d0d5616d213ec03f091a04143788e7d06b62f3c5e881f70336067c0d082790f1e11ec345868d0bee1c5c1ce8bc104fa3a8a3c7caad06d23a8c1b685b88de31234082803f03fe074c0f18cab000e34bc01281d9070202343c78058891b123401f8ab7014e077c0e981d505723fbc0ef9083077e0ddc0ef9083078a080c0ff8a830c4217a437b8b4507be0e842fc84d90de12d1669d8f31196d2a0e65d8f3115052ade246803f156e1fe61c087f908820da255bc1df03a6420c1e2820303fe07dc5a28e2508f62adc1b54b4583be1fe4234846308c2119c5a28fdd02ee351465f81a115392d1663f8cf5168e2d1478c83f11e8d123601f81df03a607fc082848d007e077c0e99083078a0efc10181ff020a3fbc69f908919723b4c3108381011a421c7b3801e891b40c4240cebd001a37da10fcf31197100fe5ac80a7007d07e61ca8faa807f2ff410f84811d1e2d6401f80091a663cc465781e3078a400c0fc839e8903087c5fe8b59007e029c5ee8bdb0c8e19fc2408ead091a1144231846108ce3c6475a837b0d4a0da432d847b04ae1a2c13c8250891b191c2268f8d09b20dec7bc44818b422ab41bf849506ce120423184671e32108c2e885cd037e1b12240cf8d083e0d4210fcb59014e120401f8b590c8e175c2ce8bfd072e19fc180878915c2087c2348461069e0d340018bd51d4e1afc26c850d074200c41eb848d1ee62a5404b801f003a06f40754bd584223cc46588bd51959087e5ac8647090219fc22684d9073e0efc10f448196b2191c2eb859d15c22ff43fc846308c20d3c1a68d4306ce12042468af89f1b191c226844b092a2a527c1c3ef15ad3c6654a859509361afa77bc6f30dda0c643ac4ea78bae191c21f84c5095615e43948e838dea1bac17587108bab065c2ea4e81832e402a6b3c2f10e21350e26c843f1f1a0e8260dc2ab0d890e0e1f7838306cd087e323844d08960d4c281821e97fb40c401f448187de175c32384811fb21d043754bf9814e094a5acc03f020a40c475285d7020a1e247538b5920663a8a5acc6a516b207dc10881d31a5e40f423d8bf900123a2a5fcc36b06d20f5c1b6839d0bc616d25ebc7b107021e3e1df878e97ab1a945acc19b033e068413c90388ff30e041b383d7073a0efc1a9403f8ff2003c01f4b55889a0d44577c4d91e951e1e02b822f05e607b201fc7f90f0e00fc8474ae18bae078c1e28ae08ff31e1c01f90768f0f1e1c01f87f8956f2d5435f4aaf8c8e0e0c1c38a950d7e113424d84650b291fe63fc8aaf156d2b5624d8594955f191c2eb905f1fc60c0456a839d07ae0d9c1b5836d06fa0dec23d849b155e3e8c3528b5915de0d2c2ce4b598016322a577c48d0b2a118c1ac85a5001637b2557c5d71fc62f5c6568aaf07a6165256ac5d71fc60efc1c0800706ce100c58b8480955f175c7f18bd7070212023fcc1051d4a175c3fc839d07ae0d9c1b5836d06fe11ec7518fa30d4a1e2475347f9877e422408283c519560efc75285d71d461e2475386a50ff2178c2f285b50cae0db47fa47f983aa074c15c81f703fa2d6469787290e56100c0128f3100fa028c0ac4787807e3a040828e7d17862efc32385d7060239fc82f8ca50f0e1fe41ce83d706ce0dac1b6837d06f611ec24d8fa30b2a1a9423183d31d0616941ac47f9977e2f0c1df85e309020db42da86a51d061fbe2d2906a89030d9c1ff84808f0f041473e8bc3177e191c2eb83011cfe07540e98ae1057207dc1df8b590e5212041b6837d06f6165454a8ffd1e323a0c23d83630d4a3e8a240c35306ce118c23083ef0b29110e2348a8f06a611342ab821e83f3136423d86be811f02ac072403f820a023c01f81df03aa029c15c86470ff1064e3238f8e807f077c0ea81d305f607dc83d8ed503fa07e46b3803f19ba41e47948f46811f2f540ef808f0c8e12040ea81d305720bec0fc8193007e1fbc26c850d09f6140c1cf8249077e2abc233844315aa165c3c34ad595aa1bb438882f104a52abe1a983590b4a2bbc5478aae95df131c0078c1b071e165256ac67f0eb2068e18c8254807f077c1e28041007e3e0c0bb839d0bd6058c1718411034a068c7c447ef83be)))) (q (q (q (ReplayFast.packedGroup 6 0x62c29081a1055a058c0ed81fb043a3d1c65d421d8d4a16da0fdc5e70e723b7c10e8c050b7216dc3f984bf0f95076e3238af682c719fc58e8d410e0e16dc3528d4482c30efc1e287bd02c2058c0ea8b3f20863b7a0b1c3bf1f3a11443de82b9014e2fe479882571976416465f41619a8a3d246a040f78aca101205fcb7f16fa0d1a059c03f0b5200c40598f670b52074c0fb81ff21062d1c1df8f9d06aa11441bf848120fe10e2059c031007e16a421a80b303b2076c0f0818b030e068405180bf03f6188482185b720da42342f3839d073e1cec35686ab039e14841f183db0f3e05840b180f7174507ee70d81b500163b4a05fcf3b09c611f41ce839f07be0f6c26d80bf0c4216e42db908d06da1cec35686ab0ebe1e7c2288ab7173102fe04f826f1bae364413e8e6a816710d40008031007e16a42f786cb0cfe3e1c0ea81d3057207dc0ff820103f6420c1df83c507863e741aa845106da028c23e82730c4216e47a485b50bd2068435682db0e0a06243fa8257017e2b0c0b180b3169d09ce2d48cdb1da630ec61e809f04e604442bc8fc50a721bbc3998289033d09ce2d4827288fb16a41df835506da3e742288f3b087210ec2458399090a375a21ac031052600fc2d48003086a07640f1818b030e06843df87f9004a11f479d8cdb0c4216dc13786a519bd11f623e826f0c4216dc3528ca08ff31fe479d8d650c4216dc13786a51ad11fe6690826f0c4216dc3528d248f7f03b4013802b08fa18842db8fad0d4a31da21ac03f000600c414981d321060f1421a87bf004a1fe479d8cdb1e9219245ed826f19bd1fe623e864917b63d241378ca08f7f074c8418293007e1efc6b28f490c922f6c1378d688f7f16a41df835506da3e7422882931e7610e421d8d210732121221ac03103a607fc01384348a531c143f58fc2895f122c21c44858c4216d434085f888fb31cc0158c9c886b00c40e99083078a3e1c149803f005611f46388c7318d62bb41ad843488fb0f140158bbf18e110d601884e30a5211f4712429387ca080c111c4af03a500c601f84350b56121414983970c4e088c1bb83bf073e13640538647072e000c2268463069200c479883d50396025400f403181da0e5c01880470396007a111c4330d96088c3df8e57193e029c0048f311a451efe7f0898d0f7d088e0f183c5073a088c1cf47bf98ea002466547bd88ce3e72207c1e303a9088e2a281d30bda17ac2908223081e13d431588d70f79189e2d1907d155a0dfc2af875f06aa1104231841f07aa3cc42044435886a075c0ea81d903c62f5424282930c8e00fc2d487f90316061c1cf825709b206d4053844d08a2119c82c8ee319d607f47988d70886b2f543fc839f09b200fc2d482b90526189c0e981d90316029c323844d0d7e118c233847b1ace1bbc38984348c4f0e741cf854509b218a415c84850526073c17d8f870bda17ac37b852105b6189c3778713014e191c22686bf08ce11ec62986868f230b1c27a87bf0f211fe65ea8485052600fc1df83c520863d247ce81d308ce07dc6758c5718aa029c56a8f311dc607f43fc4ad58336067c0d98ad497ab2f5401f85a9090a311c62482930c8e074c0eb81d903c60ae40c3818b19ca0ab405382551e6235b456a80071db92f5601f85a9090a311c624829303ee2f540ea81d903c6061c0c58ce5055a029c7988d6d03fa3b747cc819e97ab07dc01f8485188e312414986470572073c5ea8e69014e2f6c12a826d000609846e38f991dba07f46b680251e7233927ccc19b15ab06c456a4bd5890a0a4c28680a51fc2263435f8d6d19ca11ec0fe83c520063b7259fc5a903b2062c12b83bf0bca3e74228865c95ab029c7538f988e0f16a432384670ebe0df41bd8b3f152a19cc223870715a92f3e28680a50d7d2bde2d380a715ed2e9e11b81f0890b0a4c2eb8647090a00fa57cc2ed045e0d1a149caf905262f525d2c6f70cb11db65d38ba5068d0a4e5e78af9007e16a41498f3b0016074c0ec81870342065413c8fe91bb10a4e01f8f790eda0a4a7d8c6a50b753e8e31d86710de53e560e585a3030d3de62d181d31ecf07640e581869ea309bc0c546598d4a196278cc4291f8d3ad60f181d29d4f1924133904e9a8713440754bfd847618ca5e7c03f03ee2f3c5a386e117fa2f040078b4718ff00346fd4bc197823b0257bc26f15ed2ff68348bcf8dc22f3c57c8bd58dc22f525efc7030a421e7a5edc5a915ed2f5677c800d1c392f461f0839c979f2be43b68293001e2f060058e08977f0efc7ce84510872121c2458d0896b314dc1ea4b5588460d9a5a3c1b703352d167d8872095f33e5401f4af78316094c0ec8956956f0e7421c83d708f60d92370c03f0dc2418a553c26f04a12a0e277902a8ff335b47a48d708dc316a43e8448d89b210ea13ec48b201d0416370867a8123168c0e5838b0ba100fe01f8091020a123413e87f8895f0e742f185fc84fb00fc0488105091a080c13e839d21060f7c0f18a8284fb041405383c5077e00fc1018091091a0ddc257827d07be34ac7988ca684fb0414323803f0742136422684670d7e11ec13e86210bf21cdc38b803f0c420f041e181fb040207dc246819b1c4a06840f085b70d5a1a943558bdf0f3d09f601f8091020a123413e87f983a6078c3fc839d07be0f94541cd2b1e9e329a3fcc1d9077e) (ReplayFast.packedGroup 6 0xdb42d682e106d21ab41b383d700961bfc2a384bf04f61d143a0873f0e6a16442bf8343067e0ce419881ed130600740b2808d081217bc30b85d718722ba45f481df13de26b429083090e4220043e583c10739059619c834303da012c2a387450e821cd42c8858707aa20fc04d89ef135a21fc4e6806f0a420c240b2841300061f2c61d88010cfe1c7a4c1c69706da0b841b3827b0b2215fc00e8071081218442ce841713291a5e1b682e106d20d9c13d8697033e105c61d8003130616744cac6490c7e294241fc1df03c62bea34bc36d0b5a0b841b486ad06ce1bfc26c827b04be1a5c41f809f0e861d0433a859d0b22161c2bf80030f522654204802507aa1ec24cac7450e820d0c19f83390662175c5f48c6103be27bc32889b6930716442bf861100e6102241fc69704be16342bf80c5016e113420b84a68d5b267c0da81870312067441f80b704bd0b86356873f05c219043a1869b0b1a15fc25282e10d5a190437f84d921220b8439f87430d5a190434d84410e821bfc26c86eb0bae0db44c18355182216442c383bf07aa0e7401989951e81260e2c8857f0d5a1cfc3a086ff09b20b8432086eb0bae10142d6836d0e8a161c1a18331130630cc3b283d51e622c9c10c87cd13cf080c504498386aa16442c383bf07aa00242b787199e622cba356c2e104f60db43a1873f0b22161c61c8c2906ae11441aa83bf07aa1ab4321869b088200247988b3a8d5b30a4622839d06ba10e2314c7af13050b862d6804b04f60db41708c6506ae1a94340845118c21ebc21c8c4485c3192417046278c4e3082170c7410dfe136439f86eb0bae279c35282e11842304479f803e85c3175c4f3836f0b5a1ab42c8857f080a1d0437f84d90e7e1bbc15c84bf0eca012c2a387350b22161c1df83d513ea2b7c61985e70c5217ac38c852105c21e7a4fac009073a075c1ef81f71e8e2cba4f3c5910afe10142d6804b0dfe151c25f827b0e8a1d0439a8ae7186e309462c8f5706de2a8c29085fd0f960c24400871e933f06d401046ff8b5a0db437f836d16f60e7c13d8c390b5a0db41ab8451133e30d43d7843b1859267e22887430e7e1a943288c370c821a7434d847b133e10dc616499f8e8a1d0439f843f13ea1bba3b2c36d06a909ee1b686cb04f6012c4f386cd0df22e244fb8357158a28a422887af0eca11ec21b839f18591d9602587450e861cfc55886810eca10ec4cf4ac58d96161c2bf85110f5e28a61cf8c3493ef1d143a185910b0e15fc5628a8b148a145c7e583d493eb090c51449e784f60db437fcb7b0bcd09ee13d86ff0b5a18842f086f913ea1b344ec86cb0e86161c2bf834306723cfc0f689e70f5e14424fac7430e7e0d0c19c89f503da3cfc4ecc4e518ad1a1e38a86868dff09ec2d686cb06da1d0c3a085870afe1bfc31085e306ae27642888acb09da242461f49d988a21ebc32b8c5712131d1439f839d073e0f5c49d8a070c351bfe5bd85ec89cb2764259c7450e7e074c4fb83a0883305f40f6427b95be16b420c86cb06da1d0c39f87350b22161c2bf8c750bc21bf437f86f90bbe09ec61a89f504ba1ebc1ab83d5185a1444228803300a62b3448484f109ca049c21c8f8b09661e7263ac5ad06da0d5c2288657186a0d541df85ed1e7e077c5e6427b8d9a1be461a87af185a09ec1ab4c71980e09246304c558e821cfc539ca730dd5314e1b687430e82257c2d885ad1341311e12d8178933707747ee49998b0e15fc21f851093073ffc622474993061d2449d899a92ef1d143a089770b5e27ba4c1c7450e861d044cc893b0d9a299453485af130526663a08a3f188616bc4cc86cf1301310e3a1874115961b3c52f4c3b8b1a15fc05384a6980b0ce41988ff297ff16342bf84a697b70ff40048b2897ab1d1439f83430662085410983fd0c2925e6323897897470fe45d14bbf8e8a1cfc1fb861497472cbc0028b8297332ccc0048c2096ff066c6044b7d8caa05ea5a7c1a1034a066c5fd4af79276075a4c7c7450e82263a576c59106863f2c04d4ad58fd61e72505c6a518ad17e62fc87450e861cfc5054ab780162ffa50ecb7700162fda4fcc5f11431276649d81d48d131a9434447bf93f21d1439f89d914011a5e34b87be942f310c38a8c4493b317c44fe47f998a21c5462647bf8b1a15fc32584a68f7b00ac0ac47b3840607fc58f43458e8a1cfc1a2470783ba3fba355c4d905721bba313c6a5184917e63f487450e861cfc50b85f11439138e26c86ea868b12141a289b2890b1fa43a2873f13aa17cc4ec447d83ba05da21ac00f0f6502d6046801d00ae000c03a80b501f90f8e3098732864b0aac363416782ce1f143e1874b2046022419280e487b7026c11e802084fb04c409a82ef019909ce2978516837f06fc0ce4195842e0864118819c82c718842f54161807e058c7bc8163007e16a4059864703a6075c0ec82b9030e06840b08f45032905860b1803103a6078c11183e5007e02cc323816120da35047a78cba83b7191c28680a50899058e0b18031040607fc05981db07be34ec0538f31196e078c84041db807e00c4059864702c6426c0ed41fb8e2617e20edc20303fe07dc0b0839d21060f5c1ef81e31a763d1c65b4163872e00fc05980310bde189c10181ff03ee16a432386cb02c20e74841839f07ae0f8c1ed85f50fd207640f185e7030e)) (q (ReplayFast.packedGroup 6 0x1aac2f785f90686048c1fc82190e6a080c49082c514fd1d962cb87650f491cd659d8b370e2a012c00986210df22cac2cf8b32830707b40c18bf88d5717e435583b11e991aae2cb86ab0f4a17e44bc85990b1a15fc19c833107760004016844f05a61cd41fb8ae50f7e12aa39ac57f066205645c18baf165e04ec39a47a5805e142c1dd47658b3217e41d180a5069e1132355c5f90b2e1d142c887650f5e1aac02f87bf1f791aae2fc87a50f5e1d9435585970bf20ff457287bf882e2f523d7c7650afe17e41d185990b1a12ac20a47a597060ff458840d9928a24d406c88708ecb17e42cb8bbf17451cd662e87410e7e1f4c4a3894d0e371b344a745f98b2e25e419c83310f920b4c2bf83310b2e1f240ac8f7312f216441a183390b5216cc0fa883f014e000c0168219013617e41a287d28d5b1a5c162883c8d57003460e462992fa1efa2fcc913068a269c4198063165d16ce01483cd07710dbe0f68054817717bc1cb80bb06de0f7c3f484b38b520f665678bca86df17bc1cb80bb0b2215fc20286210e8a1d0c3a0834306722a8c550864f0ca22a5c513834d130e3f040c081f703da0d141a785e515010926381879e84271d1439f818f049202ec1ec84b30bf218542eb836f077e16cc53a87450e7e186c1a183310426002427281d903be412c58d436f8e7e1d1430a85d70c3607dc314800906de2cea314c73f0e8a18542eb861b03ee08441b787a48bf30f640c782490b2215fc1eb8407121616ce012858706720d641aa808d00ae000c05e81111fc204ca259c3d90176063c2c8857f0b660efc2fc83d7080e0094259808d185201640ec84e48bf31d1439f86150bae30a427281df20862f2a2d9c0bb031e1d1439f85b30c2a175c4848c288b673ca40c744b38e8a1cfc25943d98176063c1ec83d7073a10d63a2873f078a10d458584b38bae1ab430b43d98e8a1cfc30d861503ee175c1ec884f086b1394821883e87b33ad4585836f95ee0e7a05dc4b3031e16442c3857f080a02ec1ea80fd81fa16cc1e28b0081fb0d0c19c81f101fa0f7c1ae876a81fb0d0c19c81f10e861d0439a8b0711122b8c1ce81e304ba0f641ee89d101fa273a05dc5910afe101425980bb031d03f637c87010d4a1abc7e8871a81771d141a1833106de0efc07e8a6b183a02ec591821907ca279a05dc34306720cc4012808d1e8e01dc02b8059042a07b40da80bb1e6103f61df834306720cc41ae843507c22cbc012808d1e8e01dc02b8059042a07b40da87190177062405d80fc886b1d0c3a08343067217e42f185df13ae2a940f685af086a264a2fcc7450e861d0439f8aa115461a9437c8c5918ba190434d847b18190d763a2874106b916ce3a2874114d630745468a810df21fa48368fe486df0d0c19885b3183a0e741f28b231e8e08541b781d903be412c5e545b386860cc42b7839d07c22cbc7a381f7042a074c0ec81df20962f72259c18f049216cc2c8818f049230843a287410afe0efc1e28b090966101462b835d8c420f7c55185e506ba3f02259cc210e821cfc2f7800916660094046805903b227640ea84b30d5631822d9cc210e8a1cfc1ce83d707be315c48486150bae3182124c7af0e8618fc39f858d0afe3cbc124863f0e861d04339845103be3cfc5e58be717a61106243843886e315fc2c684a306e1092631f824886e3265c4c28c5c84931ebc3a187410ce611440c781650e8a1cfc12484e503a6075425981f70572136430d86ef07ae30a41b0862914a509262c8857f080a0dbc61f81d505721d0c3a0867308a21cfc2ce85dd049210ea1b7c1d306bb0d0c19c81f7090a07b40f890531e8e1eca13dc7af1869063e608800d16ed05963a2873f0b2215fc0c7827b02ca175c30b861503ee0f5c20390170b66241a0b2c18f06860cc40b285910afe10141b785f9043209ec1b687450e86161c1b88c110c420d5c55084510eca0d741ea843915723cc42208c2c86e317e40fb87450e861d043108ad120da17940e9436f8b22063c2bf840504f60db42c38c1d18660d541ea836f006231621b7c7430e7e0d0c19886410d3a00245978f47011a08540cb801e84f7063c0b2827b06da1d143a187410b2216342c3857f15d230a45bd837106de0d541ea89750a22262c2518c6514a62ae455f8a1f1566188429085471e4525d66148c39014e3cc45e88b3a831f0db413d897506da260c3a2873f0bae185c1b4847b1ee60f5c0fb818f05c316cc1708c2c93072f5c1b68165186640043108fc10b6e07dc0ff81a103362fda0c7c6471f1e05941b6898302c200c461941618c4240041b48fc10b6e11ec0fb81a10d16066c0c7816117ed260e3238f8f0246260c3108c589307191c091816506da16dc2ce81a10bae31648008fc103ee07fc5bf46ff852e2cba356c1f70b671d0439f81d70d560e82170c7410e7e075c355843c8493136437741658b66059417086ff04f60db44ba84d90e821cfc37789830d5a048c1688249172e13bc5fd46ad8d5a09246048f3f0d4a31c2356c5910b1a15fc1b386ad08120da47f084a693072fdc168824892eb2ef461c45b385c20db41b3827b0b5a05942d58343067e07342d98745067207b44ba8697107e0b842c8857f0d5a21fe54e84088d5b1d1439f83430662100c2eb82130c2d1a5e1a1833f06720cc40ef8be8878300940f841658d2e) (ReplayFast.packedGroup 6 0x31242d28c570d4a1d0c3a0815b0696080462e86f918a629ea100c129186616642cb87410e7e4174375415b8b4231242d28c570d4a16a43a287430e820d0c19c8a91151617840f689ce825304a41a183390f4904e653e8c18825304a42cb84b3177e056c62c81390b4216945058c48827312cc0ad8297040204e43a1858d0afe129c4f0415b896608040948597177e1d143a1874102b627cc4f685df139e16a42d2834f17ba315c5be89da82b7165c2598bbf0252056c2d08c4882b7056c2cb84b3177e04a414b82010b52169462b84390b560d0c19f864f12ee105c0e642018252165c5df8200852f04a42cb84b3177e08042cb84b3177e04a423d85990e7e1d0c34d8c5906d61d0414b8681090609741d186eb13d6075449d8c5c852f165c2598bbf06860cc423d81290e860dac1fc8219165e0da41b689af052e066c0d085c30b763122259c5e70b2e1d1439f8129183a185c0fb84b28bcf04e44c581290b2e1d1439f85fd0c2e04e42f3858d0afe128c4cb820113be177c4e485a10e8627843a289df18920d2c2d689c48bfb056c09c85990bfa40243bb848703be16a45f347778bce40242f087450afe163409c85990b2e17f425185e5150a012c3a0873f0eee18541fe83a30dd62ac400486cd16751dde0948765879a23ca2f3c1290272165c3a2873f0bce1ddc3b286168eef262c3a0858d0afe128c4cb89e28ecb179c80447558b42217a2fec7430e7e16342bf8f2e8bcf165c2c383390b5220fc01483cd0776016c0018103013e04ca100c1df0b522f720adc1390b2e04a461f8bbf182a1cfc3a28bdb0c2904a6094813902b6077c2d48bd28253165c0ad85fd040218842f383bf025216a441f80290776136435541298b520804310812900961c5439a815a8bfb04a4100862100961c540ad86f90bfa317c2d3873583be2f9a2fec62100961b3435542018b420802287c0130e8a1d044fc8a0c840304a41a1833f06720cc4100864d03061c546268417156e02fa100c15b1896169c42f415b8252080409c812902b61b2c2cb85870afe168461e86210bd617a41df86f90a1e310428a85a7005e2f4c1dc83d70bfa05dc0fb8b4e8d0b04ac04e80ce82b7056c34281290d561b342f646ab8b321cfc3a18f690d351a1609485990e7e1d0c0ad869b08f6165c1df8a3b0a1f1b2c3a0834306720cc41dd802f00520b4c0f888871276248a0adc12902b6120c38a85a518be1be42d08c4d0c4217a2241c04b0bbe004a0adc15b0e2a08062d085a50307012c009862114dd056e0b18c4d0bda167c37c8c5e825316642cb87410e7e04a437581830bde15fc1a18339066200bc01680291776056c1698b3b04322c2c0f8820303c624444d380f51355060e1dd83bf0b521a5c0b185a118a104a60c186ab09b204e42cc85970e821cfc2c3857f0a2a1bb4287812917f60ae409c81d703ee080c594802d033e092c001412985721cd409485a7087a075424581df16c504a615c85ef0b4204a45d5877b17662d6c10e85b503420db43a087430e8a2b4421e8f6508f628ac1218684825310f40eb843b03aa03ec07c848b0906080c100852703c2078c0ef81510eee3e2c09484590b522f9239acbb70e6a317c2d08c4d0c42012c07d80f908760754185855508b2115c0f081e30e3e3ee409447358b4e299c5f341838d56136409c8183188a319421e848b17191aae26c81390b321d0c39f869b08f61aac21e8c448d571d0c39f85990d3604e42cb858d0afe0cc42878183094a056420b8bd516d6001458f83f90bf300b403e41838b32165c3a0873f14b10606245843c81db03b439f85870afe0ce419886cb09e20b1428a82d314c6264451f41398eca1aac3aa81811322165c4bc875503021cd44d4833106720b4c0c181390bf21cfc1a180130bbe178437c825d13860e8c0f681f100a6169c22f8bb28e6b06042cb89790d5617e409183f90e6a1ab610181d68303165c4bc833106720b4c0c186ab0bde17e42cc87410e7e0d0c19f8bf91fce1ebc09183f90522086439a819b040606040f686ad136626c43678b8d02762eea3d7c5990b2e25e4198833905a62fe412b86ab0eaa18844d482c51756168c356817b17211d560c185f90b2e25e419c83310eca0b4c3aa83a30f5e1efc41e82c516be00345ce483d8eca165c4bc89a90f7f165c4bc833106720b4c02586ab0bde17e41a1812307f2086439a8203131e29fa3d7c7450e820d0c19c8a65149617944df87a58b5207b23aac755014e1e923aac59712f20cc419c876505a6012c35585ef0bf21d141a1812307f2086439a8203131e27f43aa8a108f4b166422685970d5617bc2fc85910afe102c016834f0775060e2bf833103061e943df87af0b2e25e43b287450e8225b419c833105a62eec36789488f7f060c35585ef0b2e25e43a0834306721efc3b28bbb0ef6167c2d18bb303da2e4437c81df12391efe2bf83310f5d1e960c186ab0bde17e42bf83310096004c2ef825d07460e9c3d287af82ba3f840ac47a58096004c2ef825d0bc21cfc1a18339123e07b40f880530b461dec052810c8307165c4bc85990e7e15fc1a18339066203b40ac82d30f4a012c00985e10306247a3d2c59712f20cc419c80ed05a615fc0ac86ab0e8a1d043d287af12da252436789a88f5f17cc3ef89a88f4b165c4bc8331067203b4169857f02b2))) (q (q (ReplayFast.packedGroup 6 0x48a140cc3f09163162091c12305020e7221ac89f01aa21b2209c89301ae21a2203c8f112a603bc52443d9911a246407989128427084c00c87d0873701941ce4373811a00721b8c5df117d0d760f2817a867f049c23f874b0edd0976241825c816b1d143a080b5139627a42ef89e4816b07643a287411e5a02d2170c3a107ae3da41b542a183aa179436c428187ae407c109c0190426268c00c87450e860e542e6427b803222120b2c7b30dfd048e00c8a1d0246084c61887450e8628f45e685cf02b706845444123803216442c3857f02460e043d8836706ae0f54204808d1e620a0400e4123943a056c0cd81a1024630c451e8a891799048e3a2873f02b6185c00c81650b3628740cd81a10b76048c13d8417186d09ee61680190e861d043528c350ce611441ae84388247048c61b86a504f5056e50e801903ee0844170859d1f1e18441b582a1186e0cfc61681d7014e15fc198815d18722c9c0ad8c31143a00643a1874105720b147a18ba1032e2bb43a489990ce630d435286f910c22a940328970867f16342bf8433094d0b860ad81f70e8a1cfc2cd861507ae0a8461b833f0c8e30b4170835d89162dda19fc33f0c9630b219fcc39186228742c3857f086614440eb81d30572077c3a481b517990a8620b8a1c82e719047c7415b943a00643a287430b9e28f40cb8bcd0257077c80541298e8a1d040258a190d9a2842035ca6101de240a00cc12900d6006439f85970e8a1d042cc812b0dda30e430b81f703ae074c16281e3174225fc581412b8e7e165c15c874500320426503861680d7165c3a2873f003218541eb890b0b52165c39f8745003218541eb85990c2e07dc62a806b0d2e074a07ec0a11f0901ae39f85970e8a006430a83d7146216a403580fd1722077c27240fd86720d0c2d481ed0b4a165c3a2873f0032185c30a81290b2216342c3857f1fae009c038805b080e04ac1c0898d08f20d4a05ac7450e821dd2035c06b0b421cfc2cb8745003218541eb83c5086a2c12035c73f0b2e1d1481d80198b5202d408485c3069604a42cc85970e821cfc2c8858d0b0e15fc1a1833f06720cc40e68017003207b41508405069a01ac41f8abd00b201747eb8219000204cc0cf80cd0486105c3768443094a283c53685170d2e0dc43e68a3680d7164405a8109054204a42bf840506720d0c0f68017069616642cb87410e7e03f455e80591fae056c0008c33183a1c647bb84e300d503f62c880b50212170c15085a5025215fc2028339068607b419f81cd069616643a1873f01fa0d140cb869d01fa16442bf840506720d0c0f687450e8605cc1ae8c31186a30dc31086a513d90d761e28b0506ba2c0207ec5910afe10146198c4901fa315a150c38101690a5e0158ff0816b16a405a415b8b2215fc1a18331081208641a240b5825202d40ad8bcc816b168405a417384ba1d143a085910afe10143b5876107b20a5a0b0c5f1073902d62d285a9016902ee3a18741152217844e740b5825216442bf815b17ba2f945ec80bb06ce0f5c2048343067e0ce41988223073a07dc1df83c51f42009405a415b83be40b4084c10902b6058400985f3088a088c084815b0c4204a42d08c3082130584222817306b616a409485990e8a1d0c3a0873f0b2215fc5688aa3133a1024150805f021219fc34d836314ee257c25f86b50fc619dc1b98a8d0b4a0e6a1b9c41306e504262c881290afe1d043a28161088a2a8c20481730b52056c2d2805f02521d143a0834306720e6c546810900660f140fa8bcd03ca27ba084c3810b42004c2cc85970e821cfc4af8369160a1fe479881090dd50e6e09487450e8216442c383d506960d3c01985a112be12cc555416182e604a40ad85a10b4a0e6c6188c350df230e42f38c370d4a0e040b045e78e7e1d042cb85990dd6136409487430d36048c23d843d18590e6e1cd804b0b4a11140b9815b0bfa1a042f38c608d031c543668c5f02461aac62045fd888a0e6c37c85e70b5211140b981290e8a16442bf8343067207b434b85eb13aa21fc42745e78e7e1d042cc859714e50e6e2d285a1088a04a40ad85990b2e1d0439f86210bbe30c462586f918a21bac26c839a888b0f5c80f8172821304a42cc85970e821cfc2c3857f088a291428981090dd912ce3a087430e8a2b445958c4b160a3cc4329902514590f660ef89cc831f3ed43e141738b5204a40ad85990b2e1d0439f81730dda0ae40c787e9052e077c0e84297979a0f7c5e5418f8b520ce41a181ed025216442bf840502b61d143a0818f13ae2a8c3108754831f16a419c834303da04a42c8857f080a056c0c785e50ed60d2c2d0898710bd063e39f87410b2e16640b986eb09b216a419c834303da04a42c8857f080a056c3a289d50c4216845024173825205cc0c742018e8a1d0410041738b52056c0b987e907be0f62100c0130be227ba0b9c5a906720d0c0f681290b2215fc202815b02e6121457986970bca1be43b5834b069e261c7f641738446056e2d48bdd03be16840ad8c5917ba05cc62e8c49025230cc2c3857f12ae1d2426c8511148a048c60e8f77073e1c6444441738e7e16642cb87410dda0ae4533415b8b4231243a2874306860ce42d485a518ae1a940ad81730bca177c0f689ec82e7168462485a917ba169462b86a50e861d044d0865902e61ea44f9415b8b42) (ReplayFast.packedGroup 6 0x158434c87328f5300b41fc83b88e930d8c3a483550a6e1d7a3d2c36b0c32186c2eb83448c6f18dc5aa8fc68f4317641fe83b88d831324360477b884618ba3bbc1b50b462d1c0c4904b033a0c5415280128eeb16a40c4476f8e1a1c442bc85330e661bd23b5c5330e1d01c6119807101351d9626984cf0ebd1d8637786f50c761c423aac56506321cba3a9c2351f8d1d26060855f0ebe131405a47478b523e741dd8355099a1564297842101691d161b3836b01db155c07647438df219723a0cad50e091cfe276843a8e6b14fc09b47198a7604da37fc1c7030d1b660e381888daf131425546ab8df21b5a34bc42d0c691a0e0da86608d0308440cf46778a6e02d2330c18705da0622314c69d0d42132436446278aca1cc21f1c56507c518462ac855f089d17f628486be81db131c07645e787ca0e822f2c3cb06fa02d22f1c2a70b75057618b856302b9170e188815c8ad3159c2b4861c8b7708dc173804a8b6b06dc2e9459596c216460b7816d036a006a2c6c16b02da027c7cd45878c96112a2bfc42d0c5d15d62b181568a531314287c55f01691396392869a89c7185c30e8a25033512fe28483ba8967192412944a384de093a242c64904a1120e012808d157a015c20bc2f302650ece01685db07750eb626486c6874b15c42b985750d9e0bfc2944361856a1e8214ec29d0ca21aca1a2c56106890d1e03d80790ac60c5c3de434586321a6439743438c7e09ac127433989ae03aa198c6050c650a067e3863304f71c3c12ec5d704572ad438842018cc20bc42ce85d70e1d060e28486470776000422641778a6214dc226401380262be209cc013155d04b6009812c8247004c7c6410980262a52076c0130d050306009822a8177004c7df40b580261652025c013068d006624383608027048c00985db00323dba009c123016a166c3a2873f0096185c5ea827b016a166c091804b177e18fc7b983fd173202d42cd812300962efc322863f018203b449d82b90e8a1cfc30b81f71ee61d0c3a086f90026042409c862715a2310c0e985e30746076405d4139816a166c091804b177e192c06086f90afe163432284a30c7e3dcc1fe87430e8200243a98b371652121c55f4109816a048c025859b1ee60ff45df813881db02d42cd87450e7e0424025c0b50c7e030407680130686012c00c87450e8608042f081830b9e06840e981ff180e28f40bb8be482f3095c0bc420181da004c37c80c081db02d4322825d0182048c0768c5904023d7c27881ab175d080607680b5040218fc62b42018402030409187430e820ce419886f914d2301480282d2840303040768c5904ba24ec3678f5f04ba10cc3a1874117fe2afc1408b8281db030438a825d086603b45db80a30401097605a864b068a02d4322825c868b004c06080b5068a1be431f8c40868b192c05a43438df2315a12eca17187d0746035896882cb03c4474412993fe280436689fa816b030409180190e861d0405a859d0bb2059437c8c570cea3cfc12b8483025105960b280b5003216743a08343067207440f6848313823014091874113821d1c100d005024507460b280b5024600642ce85d901821d041a1833903a208040f880290006301405380a314c230fc2788bae8403048c2ec8201077e1d942f64201840223cc0ea4201824600642c383390052062c02d826d1fe204ca0e8c1650182136436c4165816a048c00c859d0bb206ac3e9412982f62f7205ac0190b3a030405a893b02521b3402585e1024609741d283ad02ca0d0c19c82011e7e0742100c0c106860ce40c18a3d03a307b424281d082cb17bc1a18331042a18a460280028253030405a893b0bde048c1a1833102ca04a410a83b3074a280c0ec81d08253059406080b5127613642f781230e8a1d042c6857f06860cc41008417068a04a45328abb0432301425584a7005a0fe41b3844d06920eda100c165018202d449d84d90bde1d0c39f847b0d360d1423d87410e8a2994602844f0e7e1d0c34d820106d6283a1a2c0c100261c5431087f9147a1cd40e842018e7e1d0c23d869b0182048c3a2874106860cc40948a65043230141fc844f141d059606080130e2a02d449d84d90bde048c3a287410b1a15fc0ff85f304062bcc5328c0502ca105c59b83f9184a12ac55d844f13e10596091816507f22dac0068bf2816b17bc060812300321d143a08343066216742598201082e085405a8f3f068a0ecc1d78a130be62b1a1d9caf30a1d0d1606086f9170e002c60340b58bde0d0c1988201082e085400c859d067207b405a834503be2d8c0058bc28403030400c859d09661c541a18339076607b439a80b5090a080436781d084031d0410089d687670304259871502461d143a08f3f18be1be425f8ac71ef60ecc00144bf8bde048c3a08343066218842f985f10ff228f410a8a0d075e284a259c5ef02461cfc1a183390662012c009825d0bc20e941d48a9f13d61fa40f68a151e7e085451e81828907048c2ec8f32816b048c1d283af016903064d4848301823142241c4b30b36120c25f8c610d4a319420b8a40897f00643a187411e7e19d45f5869714b5120e09184b30bb2317431084828967048c5df8c5d0c4200642ce863f0c8a318463286a5090716d41b6836720020fe47e082031675111622c843a888715541858fd284270c2c39041238426)) (q (ReplayFast.packedGroup 6 0x5b400e40dd932e171401140d98dee163c2c0833d065e0364399872f0d8a175c31d86f281b30b6c39c816902d6228417e816f103e0744042815f0b260d0433f869111aa035414a8b8b0e4a18cc47f822d0f2a1e2c14140858b020cbc36580850e5e04a4348868f01b20b140b4816d0b120cdc365870f02de057c0b585930682251c4228a6111c6220c52b8a330e7214b417180dd096e153c14a83030df22e1435c8fc714ba08b420e879e81b31b2c2c0832f0e5e19fc3988589066e1c3c0b4815f02da138427884eb057a0c8c0b287390df603c437e80d9128a12dc3e187b509251bee0b4816b112a234447080d5052a12dc24987b70ece038a15ec16902d61bea094c0850b120cdc365870f02d205ac09482bd0df703d407986d1114d0af63658581065e1cbc33f873102de05ac43582bd0df61bf40788815083a1044472860711b91bee19184c30546162419b86cb0e1e059439c84eb09c205bc0af816b0b260d040b387cb0b561f947e386b30df61e7c3f180f1102a08b447247e382de05a4414822d12910af62c483370d961c3c0b283230b020cbc398872f0cfe1f8c15e486b82d205ac4a580f111cd05960b4816b02c91f8e0b7816b0dfa03c418388151192107430488e48dfb05bc0b48829083a10444a4860712810c8e0b4816b02da21ac0788870857b0c7c19184eb09c2057c26187cb0fca1bf2094c6cb0b020cbc042872f0cfe162419b870f02de05a40af8593068205b40948fc710de0af44a3884514c2220c52f8a5d0e720b8c15184c3045a1f8c3a787671586050409e82c388fe046407042bd82de05a40af82bd05860744077896712d220ac439896490df05bc0af816b02da238c4818901103e21bc47f82bd058621ce39c82a3098608b456187e38fce1bf637c86b282531b2c2c0832f010a1cbc33f87310b120cdc387816902d616ac09482bd05861bf43f1890101de259a3f1c1d10cfe05bc0af816b0e760a8c26186b50fb61f8c3f3878b11ae2b0c4398167110e03bc2a9854f027e207c47a88fb050608843098699118d221e2f7816f02d220ac3e9822112ca182449248738bde05bc0b4877901de20ac3e9841112ca181c4ac47798bde05bc0b5881f0fa6104447f860711e91bf62c483370d961c3c0b4816b0e461bf4481472381de14b44b441d182d205ac0b6887301de21ba0b3c73b0546130c0c786b4825317bc0b7816902be05ac0b68947108a2984471888314be1ce429682a309861ad43f187e511ae1f4c52e8607149e154c20887ca810b162419b86cb0e1e05bc0b4815f02d6164c1a0816d08be1cdc0e88993128e211453088e31106155429687790e46089c11682290442221c52e898102522ff47e385c70b92182c52f8a47149e130c20d80650f8a059c3a5811901091c8e0b588e30b120cdc365870f14c214b41718169128e1554185816d110605bc422873702be164c1a089991586200c3f387230cfe267452e8fc70b56267c52f85c5148e106c260879e933f162419b86cb0e1e29840b6888309861be435b499d82be2b0c3ec816d110605bc422858f067a10743e9879f0b56130c3638a5e933305a44a38555061605b4441816f108a1cdc2c7833d02be0a7c14a82a3053626045198a5f1446265c52e841d13321b1c4c1867f0d2629543918a5709623f424ccc5ab0b9618ac52387d709821f2a4cbc5930682171c7e347798b120cdc365870f02d205ac22f81d11326238c53082e3128e1554185816f108a1cdc2c983410bde18cc52e85f3045a10743bc8128932b1f143a580888ef305b4441816f108a05a44a3815f06820cbc10a821900be0544519819713020a7c3a8c0890e961d420a8c0d5052a1de40a841d182d205ac36986cf03a1264e0b4816b0d9a05960b2894c907f0cdc1a081ec8cd32e7c1e28af4817302e407545c1851a19142eb87251f261a7441f84c90cd23ea412880a7013e067c0ce859d04160ad42e0804b1f92051c0b784a50c6e00741b186148cd3191414685d70e4a1a74158819d132619a42ce4993851a1914392869d1f26132436485d70b82167241fc2cb107e0bc4127498f890e403a4c6c36d2109262e3d980b486df0d0419b816b02de0dba20bc535082d0c4604f80a30ace0564194832b062e0c4413b824e930f028c1648252897712ec32786b2930b1cbc35e873293070ac433586c892fb11b423980b492f30da4210836a92ef0eec20f83bc92eb14c41ea495f8b5211a41ac495384de18fc33d47c9814a1f24285859b089d24ee1e683b68763176c74143af875e0e8c1d887468bc70c340c585e3149914a620f864702ee191c35f85290899248e2308faa922317641de490b859e0a2c7a1490986fe16842e84907842a01d2479c16f02d6015a478c7250c2922261378a4c910b05bc0b4807690ff05bc0b6801a90db05bc0b483f900ed21a637c85ec90c3408c3cc485f85c61c12427c63f04a120fe32482cb0dd901c62128070855b0ab4152819c907b0b2402547f9821614d409b41f380360084217875a83df07bc19a81f2830b0cec19982a503e206123f4c0210036131c21780b48fa708b420e862a895b0a8c26180e314420222254c4ad0af612a23e8c063060e05423e6c2a30d651efe278843a8f7b166c0cf819d04a209541878231055a09ac02547b3899a13141b441e783ce07a402547af8632) (q (ReplayFast.packedGroup 6 0x238c0b7884502d2251c042858f067a057c19b858906820c9c7e187990d62406c0e887eb0efa291c16b89810eba295407787110d9201ac2d585c5035e29740b8841d0bc2022c4de803303e90b5e04783e905ba03640b78845010a265c16b841d14b90fa60b4894702d60c2c181845f097628ca16ec16b011e238c0b48947066e162416e82e31446149403542d782da220c0b588e302de21140b489470b1e057c1938fc320361fac0e88a4706c203bc52a8527097a02b43cf813f01c1074680d86b10982116a077c64d0cca01ac296870481b305bc4228229045a26044cb8a5c811f02140b7816902be05ac0e880d901de0b64415808f0ad615cc2b884bd096e1304261896112c625444b382d707c6117c1f484b5158608a4116890f0926259225ac58f02d20a7c14d890f125e19ac1b043e98b1e0cf40b488030fea1c7c33f86c50c9a199427543e38b1e160419e832f0d1e0c7e36389850d890b5e0b4816b05f20bfc49b84bb08bd023e0b480d901de05bc41582d903a2021419e815f02d60cdc047890f04520a7c16b845f063e259439e841d07c60be449b84bb12ce16bc1f48a79011602a40558757125e3ed43be86b70cfa19340b8827687d30a7c114816902d60cdc1a08033006a04641ec80e503ea1d8c0b8877f0cf90f8e14f8229064e0fa435883e2863f05bc0b4882b02be164c1a086330c0e0cc44ac807b124a10443d382fb15b21d4216bc1d1053e05bc0b480ef105608a416c815f0b260d0439b82ff07d22b0c193811910061ac4045856d083a1c844b285ef0c65023e0b480d901de05bc41581d1010a057c0b583370b120b5c047831f052a0a8c14d893712ce24bc4cb8965083a12ec22f84b50cfe1a4c4b1854d0e3e20043e587230a4b199c38844b582d205ac07784bb08be05bc415841d05b2163c19e815f096a1b1c60d872312d21bbc2d5864d18c61c143f887f311ae1f2c38b87d28977163c2c0833d065e1a4436389851835023e15f808e8663164c1a086090c65023e06c80ef05ae05bc0b4882b010a057c0b583370b2616241a0808f044208b44928965066218cc24985ef0c1618244a8895908be1d8420d85510e1e1c843918fd0811f036407782d702de05a441582d903a202142c7815f15861e6419387f520461ac422d8951011e24bc25d896706c21934333872309d71c144b444bb81b203bc0b4808f125e07440b7882b02be0b5c16c879920460c9c358845b12a2124c4b28ac30fea0cdc2c484bb0e2219c42708960811f057c06c80ef05ae0b643cc9023011e0742270c0ad01c912ee06c82d901de02140b4816b066e0d0439189690e0a19442f0892f08320f62249c593068217247e3445b8836101e07283e38232022a16bc1690e7a1cec4b2899712cd03660e8816f02d2057c0b583370b1205b4450881f05fa0364481871105ae199c33288cf01a223dc16a829b015e12f456d83e9115a265c47f822d07c50fa611483e390c2039216bc589066e05ac06c89030e1e1c4431d816911420bf40e885930682240415184c305ae3f1c47f83e90dba0f8c16a88cf0cde16721f1c16b02de207c20e822d09860a8c39d864d02be2b0c3ca83270fce40343c286b10f9a0f8c0b5816f103e05a4450814301110f8e2c0832f0cfe1ccc2f7816b02de207c11681691142101c46581d307c6078c47a806508fd101e3e880630016081a1f4c16b02de207c1a0859301b2240c0e889010546130c16b8fc711fe08b439d8589066e1c44326816911420bf4042815f08be155415d8ac310061f9c39086210d6d0b5e0b589010e76162419b870f0e2219340b488a105fa05bc40f815f0b260d042d586bd0b3e1adc31987e711fe08b456182d705aa22f446784190b9d089e2c0832f0dba24144c240d982d205ac45082fd02de207c0e885930dee0b6c06c89010546130c24986ef080e16ac1f48227044208b445e88cb11fe18245fe43e98dee1bbc26182a30e7205ac0b7881f02d222842c0815f065e2b0c3ca87e70f5a1f643c286b50cfe1ccc2f787791f1223fc303860911ea232c2a9806507d2003c10344078dee0a8c26184930dde1ce40b5816f103e16040af859306820cbc7e388ff045a107456183270fce1ac480d84070d6a3e2433f85ef0e65101e0b583410b263f1c47f85ad11da1fd40b7881f083a130c151873902d22284042815f0bbe101c22d87050aee193c3288143027e11fc7a980e088b705ac292845a89271ce40b5816f103e05a445080850b02057c2c98341065e124c397845f0aaa12ec2d58fc711fe08b43108b44897705a40b588a10aaa1ce40b7881f02be12ec47f822d083a2b0c3cf87e70e021ada25dc16902d622842aa873902de207c0af8593068218cc2f787210ffa20044018fb515861adc110870111961f2c305841111e9124e39c816b02de207c042816902be164c33f84930b561ad43ed87e70fee2b0c1138221045a22f446588ff17fa18242f7871d08bd124e33f80850e7205ac0b7881f02d2057c2c983411f8e313c47f822d0b5a177c56188ed080e1f9c25d845b869223da15ec6450507029c12a869908b5036616d87390dee05a40b588a105fa05bc40f81d1010a163c19e815f0b260d0406c86ef08be04a47e386c70d92313c47f867f0c9a1884116871d0ff6200c3f58ac30e0a0a6c29288cf0cd623da094c39502de) (ReplayFast.packedGroup 6 0x127c61540d980ca05a403585451282023c3f18543128a0c8c045886b09860a8c0b7882902d622542c083370b26162419785ab01b21ccc398867f0d2a1ad43f281d1127a0d8c07b85db01e3241438886f281b316ac03287e302d225240358323011621ac26182a302d62254291816f105202142f7811b0fa605943eb82e30d62047432786510bbe17844a1892d127e03641ec408f8b260d043038632811704840b4806500d605ac078808b011e150c2a3894507c6117a090c16900ca02140b583370b2616241a0873d0e6e1ce4575894908be25347e382270e21022e0b4806502d6225403583230b1e0cf425e84b70982250c4a2893d07c6117c06a87e3023e022c36386c913061a4c332892d126a059416f80ab05360c143e7408b81aa1f8c0b4894901e205bc4148341065e16ac2e5890d053e022c3ab86b10efa1f5c0d6862b031a17bc2f982151241047e0b4816f105205ac44a8037069224fa06ac59306820352078c16902de20a42c98341083a106c4a4893d01ab17147e3408f80d605a40b58065112a148c0b788290646057c2c983410f961e742bb87f30f023e2c3a78767011e25247e389970b8a243449e8229053e116a047c06b02d205ac03288950a4605bc4148323010a163c19e83370b12187c116808f0c9a1c4436481650b56177c2f0893f07b203544a180d9125a0a6c22d8349127903660b4816f10520364077c0330115036619b834103ea168c0be83490ba103560b4816b112a0cdc1a080ad0caa1f1c496803303ea05c40be890d053e06ba047c16902d6225419b858910be253438886650cce250c496829b09c10196035832302de05a40af816b066e16240b680f10a922054032845f0e6e0354472841d011e1c3c38887610c9a176c06c886b0cca199c46f88cd01a2147425e80af0f3a2d347d984ef08b903662c48337011e1c3c03287610bb6165c388864d02de05ac03580f1102a0354472841d02d2117c39b854906460a8c26180ef024216b446c80d902d601ac07880d511ca15240b4806508be1cdc0b78815083a0c8c261808502be1f2c4008991023d04860af8c2f0d6e137c0c740ef8d4605bc0b5881511ca10740af85ab0b9a1adc3f287cb01b3147c28e88db0692237a047c08f02d601ac07880d511ca019404286ef18b618840948c4e811f05bc0b5806b01e2205406a88e5083a08b40b4806508be1cdc0478549064602142c7833d02be0cdc2c485ef0e421ffc40088d70c5616ac06e870f02ca14843e584c310d6036436440dd866e16242eb876081b319343fd87eb1002057c0b585210e0a1f2c16f84bd119a19ac46f40d582d205ac032845f0e6e023c0b7806b01e2152419180850b260d040b686331f8e17bc2d5811b0e4205943fe8801100614847da80d501ba21aa06ac16f02d620540af82a309861adc3e5870308222b0c46e82210c162322032c08f02de05ac03580f1102a1524042858f067a05a40af85930682019447286331f8e0cc430386010236232446e807b01de0594110806308222ce439c87250d7a2cd43628b3110d61a9c354824880cb05ac03580f1064602142c78581067a0cbc03280d9024221ac25d88d101aa2e2c392831e824305bc0b580f1102a232420e873d0a920c8c0af84c302421e6c80680d30fa104860b583370b121484474813d0e1d036603580f102d6023c2c0832f01b10196047806b01e216040b5832f00ca036639987310cfe036443581210a4223a409ec6dd01dd0486035832309860a8c0b7816b01e2205420e822d0e7a023c2a4815f066e16241a081670f3e1f2c2d787e511561acc326871102ca22cc16f8419119903662c0832f0e6605bc0b580f1102a1074116873d0a920c8c19e815f066e16241a084bb07c6234447080d5052a12dc5c08621017e1ae43888b8517be0592032c16f02d603c440a841d0e7a1524191815f0c1e184c46e806501de036443584bb07c6234447080d5096e089206cc4c301b103be0b583370b12148428e88e911be038632f871081b305bc0b58815083a08b439e815f1329023e0b7816b00d603c440a832302d20c841858141027a0c1c181845f1192234419884bb11ca21ac20e84ac80d705a40b5808f128e038452e806b06160c1c22f833113f501ae0b5808f11c605a44a385930682038452e86331f8e046c03582e30a5a17bc0b6888301b2297c26182a301de05bc422808502be048422f85550e42200440187cb158610441108a4f0c1627ea090c593068218cc0b7884502d2251c0af83310c0e27ec52782210aa610443cf411f8aaa084a08ec7dd0d6d046e19b858904f503860b6808f1106036452f84c3054603bc0b588e302de21140b4894702be08b420e811d01c2046c08f8a78823b05b4441816f108a05a44a38141027a12b2070c13f083a08b43cf8327023a0484358901b08fe04ec070413f845a05140a1813f064e1ac480d82c281b303bc047816d110605ac471816f108a05a44a380850b1e0cf40af83370b120b7406c829f052a0a6c4c08a331446265c25d8a5d08be10742aa822b0e221b141b0806b0cfe291c29684c1088508ae0b6888302d6238c0b4894702be1934335866714aa01ac29384bd0e8103be0478169128e02140b583370b2616241a0873d0e6e1ce45758a5d08be01ac36e822b1f8d036604783e905ba03640b6888302d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc2ed8b9f07aa01341ce83d707ca221458940e383ee01d2045c16902d6043c0328087175a18845d483370b121c3c388822711521d842f985f10bb6088c5cf408782d605a4032810f010e022c45340e1911e01ec44d80d980ce2c4a045c589066e1c3c2eb871102d605a40b6886501aa197c448889d01a202bc5a0408782d205ac4508895021e019437b86d1177202162eb806b8c921bca032c58f067a05bc0b4815f02d60cdc2c4816d010a01ac03280f501e62194406808711461cf4116841d011603642f780e108be037417f870f0e42229c3fd87ff0fee148416d87eb11ae1e6c382862b098619342d586c91149038606c85ef011605ac035806501ea05bc0b480f3101a021c451841d0e7a057c19b858901ca03843e987d70f96148428e88a7113a1c3c38886dd0cbd0386035806501ea03cc07280d9011605ac0b78169101a021c451841d045a1cf40b68865010a163c19e815f066e16241a085ab01c219fc392870f114e148416d85e10f3a1f0c3e583d90fd63ed4382864d0d92229415185af053a0c9c445889105f205f4449828d039903862d580e502d605bc0b4880d083a1cf40b688650b1e160419e83370b120cbc39786c70bae229415185ad112e038c07785210a3a229c070889c81df03940b5816f02d2203420e822d0e7a057c3e2874b000a0222071c16b02d205b4432815f01c6408c3e1851f0a3a22641a4889c81b3022c0b5806b00ca03d40b7816901e6203404388a3083a08b439e816d10ca021419b858901b21c44453852105b603bc22f82ff0bbe226407b84bd098222741a4889681ef05a40b6816b10ca163c0af879b0f3e1fdc14a82a30e3e224c452867f183503be0b5806b00ca03d40b480f30b120cdc38888a70a42022c0b7880d010e228c20e822d0e7a16040af8593065e1ccc39880e50c821bcc3e285db0e96177c44c80ef07a903960b5816902da219425b84c3113e0f8c45240d9811605ac035806501ea05bc0b480f3101a021c451841d045a1cf40b68865010a057c32680d9114e148416d87050fe61f2c25e84b70986227444f88a50cd60f8c448845f05360e9206cc08b02d601ac03280f502de05a4079880d010e228c20e822d0e7a05b4432815f066e1624387863b01b2199c338866f114a22742ce82a30986147436e87cb08be0bfc15d832681b3162419b870f011605ac035806501ea05bc0b480f3101a021c451822d0e7a05b4432808502be164c1a0832f11220b5414d80d908be1d8417f85db064e2b0c35888030e4217cc447821900be11fc01983d503e2226401c83d881b305ac0b488910b120cdc387863b02de203420e816d10ca16040af832f0e661b7433f859d0cbe198c44e80d1114a147405781670c422d5a045c06b00ca03d40b5816901e6160419b8589065e150c2a384e909ce151444f845f1136022c39987310d321a5407b85db0b3a1bcc388866f049d022e0b5806b00ca03cc07a8169066e162404582db05aa229c448871101ab19bc100408b80ca01ac07a80f302d205ac2a3845f0a8a226c309888f05f617bc0b688650a86227c1f188a5054605bc406808711461074116808502be3e242d6889706c604f41a28c27033e003c605408780d6019407980f502d205ac2c983410c66021c2a3854508be181c44d408780d6019407a80f30116021c0b4816b0b260d043198fc70236229c16d85210e7216ac042815f0f9615dc3e187f30f021d9c3d1870501aa0de444b40d58c9a022c0b4816b0b260d043198fc70236229c2d5816f101a05b4432833d066e035424988a511160a8c32882290cfa22440728171015209da045c16902da05ac43284c10986225c06a88a4810f01940b4806b01ea03cc0b58593068218cc7e3811b114e0b6c39c85ef02de20340b68865010a057c2b684110836226c44b808f0c16035422f888f114a0bfc11082a316890196035808502de05a40af816b066e164c2c483410646019444a88290242022c43582a3010e15b420e841112922504319808f0c160a042f7845f12420594184822105c62d12043c06b0646022c43584c3054604840b4816b00ca2254291816f105202140af85930682021c22f85470f9615dc40080d90c6617bc3908321023903660358323011621ac261815f02d205ac03288950a460484043845f0a8e050a043c06b0646022c43584c3054604840b4816b00ca2254291816f1052057c2c9834101b215dc0438633027d021e090806b0646022c43584c302d205ac03288950a46057c06c85770ece1d3c3e587e5054605bc4148593068205044a081451f8e0cc42d5811b12421adc0b2822100ce193c22d80871286047c49e414582d20194090806b0646022c43584c302d62254291815f01b2050e2bb82a302de04fc4144141824201ac191808b10d6130c0b4816b00ca2254291815f01b215dc151816f1052023c09fc7e3023b1d9c3a7840681b301ac045886b02d205ac03288950a460c8c0428581066e16241a0832f0a8613a42738545128a2504047894901b20474306813f027a1c3c3978c4f02ca178434a85af07b21674486817f03d904f6392813c827f05a41b183f7127a16b4617413d8b1e1604255411d898605a40b588950b020cdc2c4832f0e661cc433f869501ee176c379859d0e2219bc326866d125a1f344a180ab1ff103de2c08593080a) (ReplayFast.packedGroup 6 0x3443198bad104203bc0b086230c4a0544413879b10261ccc25b8699103903460b4816b021e0194045c5ef010f037439280311769020601b806502d205ac08780350b1e16040b7814f029a03bc06b8bad01022072042c03505fa1b2c031803300ca020e29182d9024e1da43c682c68077018c019803700ca05a40b5810f006a163c2c0816f02da017440388331072203c1df82fd0a9200ec29182d9024e1b2c3b4900d0f72053c0a684f709ea03bc06b8433175a20dc040c0dd0e4a129a031c03700ca05a40b5810f02de0cdc2c9858906822bd40f881e300c60f54334883480c705a40b5810f00ca00dc1a0833703e22bd40f1816f106620e401d86cb101e0b6429180350a920bf41cb806189ee1f043c982c6807705bc19b85890e1e2ee4368883a806f01940b4816b021e00d40408063173e00dc0168060806f0efc19b8589065e0eec1db85db0bb21c3c5dc862711e605bc0b5833706822bd40f8803703c600ec45e86cd1185018e1df816f02d60e5c334805d03b2015c0128b1300c6074a040c16902d6043c032803502de02040ec81e315ea021402a408180ca05a40b5810f006a164c2c4808101062e7c1ea839b01e62c4a041c16902d6043c032803500c2020c0e9406180c22c4a041c02d02de05a4071408180ca05a40b5810f006a2b740af8337068205b40438af503e222d443d89cb1376148c2a482fd05b2022c5cf80d10d960ecc27b8b130f821eec04080830ee62b0c3ce80df0249034619b85890e1e2ee436889d081170e7404581d2810f23cc042c02500522c4c1cd8b9e80e705bc19b85890d961b44387884c80d713b41cf403581a200d40358589066e1c4436e878880d7021c03582d9006a0344039816902d6043c0328581065e02145d687330c821bcc2ed8b9f01b203942ef80ef162603c4079c0251e522212078c169066e164c2c4834107aa07c448b40ef87ca0e72072c58102de05a419b8593068225a4417891d0a4607c4019833f00be0f94204895c81b30b640b7816906820cbc2f081cf03c625a441789290a460cfc02f8218810b0214068406b81a203642eb806b01a203642eb83370b1218b2070c16f02d603fa06cc08702d2251c291816f105200d4068807302d6043c03285810b2616241978bad0e6618845d480d50bb61b745cf894d05c6177c49f839d07aa0f94019833e81ab190419b858901e100d6068807300ca05a40b5810f066e162406e87610dde2eb42ed8035129e17cc0708920806b05a40b5810f00ca01cc06880dd175a18845d483370b121d842ed808702de0d0419782d901b2148c06a883101ca086402f833f006600d40f8891e81cb05a419b8341125607fc0e78b95123e2d1c0f640d5973e03545d640e1975a2e7c1a0832f0432038444280250cd20582070c341065e08545d686211752162419b87110b36165c30f85810b2610141bf89090b9a065c333824e81b32eb45cf816912d603562f985f104450346032816902d6043c2c0832f1772034406a873101b21b44367896a81b31c6c4a340d582d205ac08780651772034437c8bb100e617842c0833706820cbc06c80e1128e244c49086cd01aa253a070c58102d20cdc1a0832f0da21b3c48c892512d60356397860f01a903660b4816b021e01945dc80d10df22ec403985e10b0205bc19b8341065e038436886cf105624644b5808b0e5e03644ac40e182d205ac08780651772034437c8bb100e617842c0816f066e0d0419789471052244c366808b129e250439780d98c1a035631c859d0b4e07b2068c16902d6043c0328bb90b120cdc3878073010e2b744b4894d0a461b4c16c897301a20b040b4816f105e08b40af83270ee2049c01a80370bd903460b6816910ee0a541518939097625c2045c1f702de05a41eb80d880e701940b4816b021e05bc19b85930b120d04039870f1772022c31980d112d2253441786d312e60cc430380e501b224a2068c3410b2605a42c4833700e61c3c032816b021e2ee40458fc70c66160419786f9176203544a386cd01a2253a06ac58102d20cbc36886cf12d6034639786011209022e4a489650da225b2039c07301aa021c032816902d6043c19b858902da03842eb808b01ca21d44b680d10e2103960b4859306823f1c303811b12b9038603980d500ca05a40b5810f03f62eb2039c0d500ca05a40b5810f0b0205bc19b85930b120d0406e87610c66176c4a4895b081201cc4938075039e00940f8891a80e72e7c0b7816b00e60e741df80570cd10356043806502d205ac08783370b2616241a0832f07ae039406a80dd0ec218cc5d685db12ca25bc2fb8b9f124e0e6410c80e112a903561eb816f02d2164c1a080d50c663f1c198807b162603bc4178067125103be19b858904b903561eb816f02d220b44b686dd01aa249c06cc07b01b103562c4833702d225b4388816d10ea1c4c0b581f70bf62eb4068c0d50cbe24c406880ab168103961eb806502d205ac08785810b2616241a0832f0dee1bbc0458633175a1ccc4b286410de6176c5cf839907ca255458980e187aa0094442408b8dee0212043c06502d205ac087816f0b260d0444a88a1101a021c45186331f8e046c45386d117721bbc198860701c1021e0b4816b1142225408780650b02164c2c4832f010e2eb404588a70da2177c2f08bb91132223437787330c82)) (q (ReplayFast.packedGroup 6 0x28c05383910a0e08921ccc23300950e4600085150aba2a621c4c48b143508960008224870f0a3434f437983ee3d1a1b0c1df02c50c6e0cd8d7885db165c2d942e7850a0cfa16cc0a70de10a8e1d184ff09050976146819e844b02347a38077063605620f6c4d90889006605382a30b4a0064051809f03da354c67b8d1d030a352a0f6c01903d9084e3b78ef683db028c04f800d1a06342c6898cef030b116425c4083851a402a00cc5a50031016e0068cee80a706141124019813e00040f68019055a09dc1e682ef05da016a00cc0a7013e020c0f680a30002165c02985b3079a0f5c040806100b613642ac8535081614542e081df0031014e2cb809f0146020c0ec85b3079a018426c83d703da166402982e7049e0a3400cc0a7013e00646b48fdd19f5006621d845106a60db40bd82d90032084a041c0831a5507b62cb80a7013e0f3403084d904ba34fc6a2844519e9014e2cb805301fe08e40f640538266014c29a8060867f03ac26a801e867315e42c184a480ab015402c853f02650cc60258fc90b1e1292191c55904e50c861698254863f0e2c01040438996131c065804300390c2e0b5816f00a9045e08b80f886130a340cc43078b0612aa17cc30d05f10c0e2cc8302860b0e241b44303892a1ecc22542fd877a25dc28742f9861e067a171c597041e067c18c861c85bf1c9437542dd837a067216dcd550d4a353a16ccd5304b633da16bc1c1033903260b6816b0191084e1098d72858f12541c3836885870c7439842c18a661c2a14ac0a705290a8e6a6829f801a343214ecd53001a344a14dc09f052b0a34128428383820082140c1651a5509ee0078cf684bb003c0be4249814e0942116c2c51e4d08ae24a83688453002c68842278a5e14dc1dd422582fa34ea110c44d0aae12aa109c25b1a0108063a283bc83f7142407b8529077907d629780b483c334a40e8c00b1a09073e0058dde835f34f40d6c00b1a15063e0068d0a830b003c0c1c00d1a0d05f60058d0882cf0fdc1b3836b077203b41de4165801a34120afc57b0a290546186883c825b009c096414f8b4e178a0a6c5a90e9105161bd85e482871d1c1dc4081883e02020a0c2a7030902e626880b8827f169c4a9413d8b4a11dc1ab41278c961052092c5d711e104861c88922823f00a449d411d8c86242a08dc2a901d503de2ed84be81eb168c2da40f38bb6060a078c64109c9039631f84a281c7133c4c140df805a21b206ec5910eed0366269836081af029c2c340d5856e0ce2069c64b1e8503462d48354811f192c5fc408b856603aa043c4250135021617a85390e1d020e00680090b523412040c5850b1610841aa83530b4a11e2039c46706ad019628d85790a31018e31f867880c300a41dd404d8c86127c227403b87fa244201bc7150d1900d60b4816b021e05bc19b858900ca00dc01d81df171e02042c9816b00c605bc01d81d902d2043c032805500522e7c0128581009a022c0b5803b00c605bc03281e1006600dc01a816d10a2210c40c88090a920bf42918072809b05a40b5810f00ca018c01d81d902de01540128b1300522e7c1f28087175900ee031803702d205ac087806502de0cdc1a0803b03da01341df88f3005200945cf8b130b52020c030808f10a20f843d88b9a810701341df8337068200ec0f6806502d205ac087806311e600a45cf8f9d0b5200dc2c0833d02de16241978399010a1b2c276870f0eda020c23387310e5e2ec432286f90b3a1834429408580ca05a40b5810f00c601341df88f300522e7c1cc83c3006600dc01a816f02da2ee4047881910120214421408f80ca05a40b5810f009a018c1df88f300522e7c01285810b26022e0458408810b0bf42a482d900e7049c3b4900d01a60532026c03700ca05a40b5810f02de0134420884b00e6205c0428bb8809b0cdc1a0803b03da00dc032816902d6043c0b78589009a02063878bb900c20204041c0830da21b344244083908e1b4c431408180c201940b4816b021e2ee42c483370e1e160419787310e5e191401b806502d205ac087858f02de16240b6808117621be4412880b0b1a0a0c5a08479015a2152040c33d066e0d0419785a70b3a17645cf84ed0eda119c33983e3088d0186032816902d6043c5dc8589066e1c3c01b816f108a216c36786f910ba2ec431f85a704de128c25d8674809b00ec031804d066e0d040f680610102020c01b816f02d205ac08780650b020cbc2ed83bd011e21640688bad0e66188406a8ba881a3176c01b816f00ca05a40b5810f067a0cdc2c48341065e1c941fb8bb5173604f45a888570e22121c37986470ed9020e030816902d6043c032839f173d020601b806502d205ac087816f066e164c2c4834101ba1d8442e8633175a176c040885880c301840ea408182c22e7a030c0350d96018c019803700ca05ac0b7816d05fa0184041880480c300d42a486cb0076018c19b834103da00cc01b80650102018429182d9024e13dc3dc876880c30bf42a486cb01a2018429085ec81030cdc1a0803b03da00dc032816902d6043c19e816f0b120cbc04280d10102148428e84db104a206c3b684670e2103460b7816b066e162416d82d5104a204413787108103021401a82fd0a921b2c0328791006a0bf401b806502d205ac0878add0b0205bc0af859306820cbc2198081201a) (ReplayFast.packedGroup 6 0xa34118470d8e1a1c4427d85390e790eb636383ad099e112a118c19d0462067a3b8c20b033608fc3d2476f8e1a1dac3b0870e8edb185c1ff872e8eb30bac16947338e661d642b081268ed30abc124476789961344225475189a21d4214dc64505351d8e2628539016904ce2eb8be2817b0c54187832b065209dc31f8254809314ec1798049026602f40014749859612ca35ec53f1ca21af4775453f8a7e3bfc2798e528a7f13bc2768e5c87330c541cc44318b52061a027c42b009e14fc1ea423988621d220a7c63f04de053a0aec239030d043e29d8478818f090c05381270e7a031c08781130056057238cc2ef0e311d8623287468ebb08245f04287850e098c12847578c7e094a3a9c5a1071a17423a8c0c501d51d3e68f8d5909e635aa3a5c74b1c7e38d42768e328e973ebc27984f11d2d19f633e8edb1c8a13cc764467d8cfa13c42768e428cfb19f4727473d8c9642421d7c2270e790e8e1d183af04e63e721d1c5310746145a256c645051a1a820afc52f02be11e216acfc50a2901e603a84ad00f10a6616a82988493192c1244541886218d209ac54102690556051815485330a643ca47498482026a0a7c14f04a51d1e31e844c8e8b18f4233844a8e7b131417e42df8bae0b7a39cc73906ad19e682086788dab13b436a473b92ee3f641de473986b203b422642b18562174a33bc35706aa131433b4731879a0d520fec1fd04063b52021c4c5008507ee2ed81fa852b190c14a40738b4a01ca30ec23705eb0bd40f844c3805a08441fe84c300f910a6092861d08521d4a391c1cb0311143e005850e840300b410046138882184a390c0091a0d18b604f862c8e3f12bc38ec0a31cb51c6e04f8da08e2f027c6db4705813e36d234fc09f1b750a3e147820d033d0b0e0cf869d0d3e15841614703801638321f1c00d07c51c060058e0a8dfb34ac37dc0051bc51bde0028e0a8dbb176431946cf801a396a366c3df14e11af62788ef48d6f003431241c784de22240c581c703ce0b3c14580e48d6b158439646b38042007411e81cc8d53001469c46a787ea0daa34ac4ef030106de0db81868d1f13b48148a928cfb13bc768466f8146373a336c0051c3119ae0518e448cd3027c6c04665800a1522327c0050c9d198e278865f858a28d2327c09f19f118e604f80a319e118b60518d908c5735240028e008c4f00146fe4625813e35e2311c09f1b81187e04f8d828c27028c6ee46099a6e00146f7460789e21112300c09f1b0917ee04f80a31b2517ce0518dde8a37027c6be431f813e146a06ac09f1b3902de0e5838b016e035418f40b783963f3c05b831e810b19e404286748be3176c7b740d581aa174a2f2c2ad0025178e6c1800b1b5d17860518e628a5314a41b945df8cf619cc15883ac8b9b379c0058e7c8b97002c70745c59bce16d60028d2e8b5f002c70941678bb2059a2d6c09f1af5161e0518dd08aff001c6a94577814637622b9c0a31ba515c60518dcc8adb080c3ef456b893e0da22aac0071a0908161028fc08aa7029c0518d1e8aa30ba4097454f83c632ca2a6c2031f81152604f8cfa8a8f18c42bf82410372007a2a2c62111f1150e0da9053033a07dc1228fdb20b514b680385b8880310041f880b48a53132c18845278a4635a2292c0a31cad148e2cb8001040113a62cb800116a613a2290c4330165147e04f8d9a8a3b028c04f8d8a88ff068423f819a8a37028c6c343479536100c1088681202a0d1c00b8366860b1264182451980163902287c0051a51080606f820089ef001469644f5877e058a275c5970002089c4c544e999fa08063d483f9040101062d48040898715a40ac44b5814e379a18dc0a709850106020835b0636029c051800d1bce37946e684ef07420e7c1f083c5003212d2272c6310afe090411f801e89c30f3c6ba44df85561b2218dc35b001a027c0048019063512fe05384be89b7027c0518d8c89ab16946a244d3811a0e421afc4ef07420d7c3f043d9801a37d2020c0a7001a16a41ec80411bcd12f62d48caa8977002469743d9814e0f64020800d097612f44cd84c3813e35fa25ec0a70082003425e44c1801a324225fc0a31ba912f62d28e1e8977029c64844ad8ace056220ec09f083901061ec859700020034256809f014612d425b85a91aee373422c811903c610ec26c83bb077e0102256c00d07b2027c18dc5a5095a12ec0ee8fdd03ba003c23e831b03a512ee1e78c7a895b12b40ee800f08fa074c5b98dfc896f16a42d28dec896b16a464544ad8b4a3252251c1a508f9124e0f18f368207040c098447f83ee3f0222fc21109c511762d48d30863706840fb831a88b711647a944438012340a20ec0a31b1d0a8616282a085cf0b9c00d441b801a375220cc00d1bf910460ef83aa87b316a41ec44078a0e102a1f4c09f1aed0f8e0078dfc87b30d6c00480188697077c04142a3834a311a00cc0190146027c151834a873700346f2434b844a15e42bd848306960c4604683d885471694151809f0b320c44000808d00ea0e6c20f85a106960dcc00f82b30462073407582110af610121ecc3730117022c00f439b811a00043c38abc87230cfc00d42a38722027c0518597079a0184151839b00c10f3e12d904c87370fec046839a874b0034711439b8146029c00083a30a2a14d402b43918002165c1dc83cf077a))) (q (q (ReplayFast.packedGroup 6 0x3a0201ac03306de009c01a800d184500d6013800d006a037c0168003004e0dbc019858f0b0212ac01a80391826122c016816b02de03fc0b48341065e05b404f807700ea1eec1fe8435042a234c0cb887e8073029c2fe403586de009c01a8161004a04b41854035804e003419e858f006600d40db84670d8a1f2c323836f004e05a40b5832f02da308c57f80e30f76307c09680f500720a445f7827f082500e61b780331846303c2c78581095605bc0b587950002113c26c8129182e1a94460882300720e7a07ac36f0066308c2c785810956009c19e816f02d205ac197816d117610d440e88fd0072077446986a511de2f1c1488c17069203d20dbc36f006607aa01ac0330b1e16041b784ab006a06dc0f5c02700ba308c6098b9b0d2a303a0dbc647088d038e1b7879e806b00cc2c7858106de12ac2c480d70a2500ce12e817f006609743e5833d066e0e1c19880e304ee00d4374837101a5038e2cb80a70c8a1d14233844d0dd21b7c0f580d2806b097439e8387006600d43738321025a165c322818b04861a7407181b70f350e1e019825d0f960cf419b83310f1209dc2d48f9e8663097414a879a8643029c2c085930a12176c2fe873d0642127c19883b50766102a198c34f0be10976019825d0bb605bc0b6878901861914180858f067a1b2419b8341065e0cc41c3879a84bb00cc2c085890a260974190c3370b1205cc16f85a50e2109762c0816f0b2605b412e80c30809097601a858f0b0205bc0b48341065e05b412e807b042a100c14686450b1e0cf47be84ad0dce0c043c486c884bb009c0028341065e0864005825d163900ce19b832f06420b4c019448d87be28c2190c0a70c8a0cdc197848d051a0c82246c16f02da030c3cd4403818612921b8c28d0f3507ae349867282ff127c7954161801a042e0028b2081e714241fb85c10eed03860d0847c81bf009c002800b163a16448188b1681931e543cd40bf805a1e8202ec00d004d00ce01a858102d205ac2c485150a22028c0854027817e00cc1df8027170a160419b8589065e1fbc05180f3004e2e142d285f100b902fe05f805d96ea00cc1df816f02d604b402e83c515e102fe05f8027170a16942f840bf81c2032405f8581066e162419780df01e71454169803481bf038406480bf16f2037c228816902d600bc246810c81bf009c5c285a500660efc1ac40bf804e2e142d28af100660efc3e58467017e03cc59e8f9d16ba04645b08af1006605ac19b85930b120d042ce81eb0dba077438783708193009c31f8b84817f029406440338f9a02fc578803316ea05bc0b4802d01be01d40fb859501df07740e940bf806603845ba4033804e2e141cb812d006602fc3c485d70616009407740bf82de05a42c68799017e402403d40bf817e1e640b08b67080605fa0b0c79d017f0e5c2c9858907aa2e042c68033072e04b405f8593068218cc4e681610f4e274a05fc397025a16345c08027170a00cc19e83370b260d041978ab5017e18d431089cc8f3b1e640b7816904223ca403d479980660e5c0138b85209203ba2c6c1e315e100ce1cb812d004e2e1482e879915e200cc82e8957006900ce0ee8b610b4e3d42013c58d15e21f14014802702de05ac096805d000200cc5ae8b75077e411c3da8b7880671634578864d00661f140128b0f067a0cdc3ce82768f8b05bc0b587c7061516363e2803304ae0d742c68b608f8b1f1458780330c9a0cf419b827702e21f3c06f85948f9f2dd43e78b5d167a00cc12b87d109b213bc5bc873d08a23d4a3e8cf5516e91f3e3e28297161d1f2e05087b48f3b05c43ce436f82de05b406140c982d205ac3e540338f8a2c3c0198af1004a1f3c1b7403380662bc40648b3d066e0d044cd8b610b5207c40c547cf82d605bc07f85a9025a062a3e6c7c5161d1f2e285802f02191f160b6816f018600245b745958b2a1f123e3c0ff0259032604f80c88f3b16543ce47c596de003c5b3479b82fe1e6a3e1c45101ad1f061f28a708f772e6c5a4811915fd1ee60ef85ec815f22c443380af11711ede0ee83aa836f168c0db47b582d605b423480ca821700bc08547ad8342311a1b8c37111851e8e1e281e310d104b641f859102590f0610189a481df03bc5ba412d825a0f043cdcbef001a2d9a1e0c12d02ff003c0058b6e825b05bc0b4833706820cbc0f8812d004a1e6c483412d825a1eb41e0883f10fe05fc52187a316591eb62c083370b120cbc3d6412d866e0d0405187b503e2163c2c0816f02d205ac2c980271e62015c0968aef16491ed6051858f0b0205bc0b4816b066e164c1a0800717ea07c4013805715de04b23d1c00718011e6e0b78169080601da1e0c33706821e6c1e087a28f5b0b4c28b80348f371e741a0832f0bde08540b7816900ea1e6a3d3c6e70dca00d23d1c79b0f3b001c3ce479f964200145b7479d800a2d9a16fc64105bd1e6e587800b16391e6601a858f0b0205a419b8593065e0b4c051812c8f2b16040b781690b2601d403b8211080903be5c080ef161d11be237847501691c8e2d187228f271914128431386260b4a3c8c63f154d0ace15981468f1b14dc23c478b836606723c3c5a10ba51e062af84a68ecb1d94363406388ee1694031477f84de169c031415d8b52070c0ae80228efb1d9c07547798ab6049a3bbc1270e7a13142af84aa8ee7) (ReplayFast.packedGroup 6 0x157c2c484088fcb01046e08db70a4633fa3f1c5a5008239642918d248a4f169402085271df51b8e0d0879688ff116423f45b983be0dd223fc43908f60da41b5836d07ae11fc2dc43b983c61e7a076c3670b2e00041b583bd01da0ee233cc4f9009516ee33a867b099e0c922c8c6df04a908be18b815880ab08bc11980548ac711a47d542759e560e042c4859106cd039e13a80e688e311c433c412d805204b2153c2a70b7502be3258562815702ac05741518b4e0542174c38105d1068e32481a2821b0294086410188ee04020b0c55902c1010e00080428c67027c31945118c8e144214dc09f053514662d08518850f027c143406384e2018a05bc5a3016d0ebe15383ae8ba7027c2e9459385d61b8a298c5310b2505ae052816a8faf1f5c1b447dd807604a40e284308fb74064001801d00520f6a3ecc4c900951e9e0ef87a68faf0acc00e410b8216007224cc4990095042e02584cb013608f408546cf83c63d822a0c6cf1bb9090612085408fa700346f747d1807e352a3e7c03f1ca10cf619e87cf1d8a122476c47cf8916124475e47cda0a219ea3e5ce4d0f93002c6ee47c781721afa3e2c31d061e1bb23dec6f30ab61bb23ddc5310aae012a399c00b1c090f061f383c08e1f027c234864b03d519c61c9875f09a2007214ac295051a1c3a15ec5570956160c28b426584ca09ac01d41db8a1a076c79a82d11fd219c47d186ef0632175c15e87328f6b176c28483b48f4f078c63447a18b220da21f7c00107de0eea3cfc3c502c51d4615787508f3b0efc823479b804a023403c45ff8da617fa3ccc00104ff169413f446f827a0d4c29e8d6708de2bf23cac19f03991cde39b8fd48ed7077c65446e38dc61daa3c8c0a3004d1e2e2be858b09491e0605a835487e30fc41bd83648ec70f24025412d8bb616cc3988f6d084204b23a3c70f04911d1605290048e77119c3a3473987d62b5a39ac2510e1f034c36fc2e505f208c436f45d384d21d2220bc33b20de165c1c5823f0ba5050e016814285c7105c1fe82e28dd7126c374c4630095130e04f85a904da163c12844178bb2130a02cc057082e016236fc2ad00750d0631e86e306811b7639986ea8da30fb41dc46c986d21e041b346978c8e0cba176c2ed1ed919de2cb83b88cb30d5c2cc8a8e8c6b00a41e683ba870f00a41c3433787fe0cda174cf2b05d20d9a319c26d1f750a3e14782310075179604f802689c7083c2718319033d170e05380268b770a440d8803a8887003422141c1850a1e2a009c261002500d60e08034862b0d4c1d3836685371914143829b051a1dcc12a8315033d165624f852f889e112c1b589790ab214bc3d9804a8b27156420f804a8b23157c0db430b8b422ab40fc87b120fa131429b855f0616012a2b5c37f0ad5163e186818b03120a9c071458d8b5241521a4c349090516260408ad6825b176c09683490a0e0eea01ac19b072a07e41bb8035003e10ac001806d008e10d22b1c77d09a2046c3b44519955a41f41bf82e98abe1462086c50b079a0f241e5802f08d21184025810d0ac6159c3e4410d822a04341748734820318fc2d2867b013e1d5c06782eb020204d2123c243048e3bda2c0c77500421d443af44298e4a175c214451986aa0d5c20f816e81eb0d9c1b4841f01e9145608685c3022505ae2cc850b02d6113a13ec6f90cb1032e13e80ca82d716642cb850b005e05ac22640398b3200e422745118a121132275c44b09f202d226bc23f054e00ea237c2f7019d068e16781a30de910d6119809a885b118c39e44138a323742201c599089910061da83ef8b2e0d621d9c5a11ec6242415a906f15590ebe18680e2804f009c3c840b18c7a11ac54740ad847e172434b40ab815621e405689b4815702c4055887c85e7009455e82f300ad0ade26b82b70d890e8e0ef81e3194d0e66321849d089d07f60fe8d3e862b0b94187803a83cf066c0ce877508620c540f3438d88c2012a1c5c59720e10e2636881d4870f17641b8c3cd01910dbe210804a869b12841b54341887e19ea19ecdf31bfe121c6fb433787de012a198c4ef1ea90cbe050846903d50c8e020859c864315742b18126837b06e40de803a82db0d340b683688617107c17ec38d06a90b5e2af8355083e06da141c44b0646113a13fc63d08ce07aa12ecf950b46072c05b888103f70e2c00f41f58bb608020f5c1eb08950496210842d0249053e12a825105f20b9401d4027804e053a0f5c0270e71079e01385e4838f009c1cc41b7804e19da0b7c02708dd05b6013876282d7009c1d74169804e1cea0b3c02705f9058601383a282a3009c0e3414d804e10020a2c02709d5050e01381fa8273009c0b3412d804e25f2094c02703cd048e01381508217009c3f440ed804e03b2084c0270f7903d6013814c81c7009c2dd40df804e0512064c0270285004e01380128183009c09c40bb804e048a05cc027021102d601380c080eb009c05d405d804e3f62025c027016900ee013804a8073009c1b5855912f2112c18181f4806b0b5c14182a9017100ce016803a804f009c006803306de00e2019c02700660dbc0854033806600ac1b780c88067009c2c785810b1200cc1b784ab006a01d428b812700ba308c5cd8c270712304a03ac36f00ba00e60b5816f01fe2bfc0138169000a1e6c590859110fe00b45e3807503ba)) (q (ReplayFast.packedGroup 6 0x10d4647800918cd1216667800918f110d64c4848b0922331a036c11b067e162c0368434869b053c14280190b320d3c82981b5069a12141368267038e0cfa242d05b161a094a23fc27913110c7e18f802088bb0e141b38425003d00e600c8038883b11ec3e143fb8b2e1a243898aa904390fa60028c8e875b0034646434f8032000a1a6d053036a08ca18fc0e90d910c6e24d846500950a9600c8599089a167c129859305490b8e132812a8467008400d806d046614aa156c64904aa1bcc37785d70f5d0aae053870d05e21d22080c27102010aa62438a1a8227324c089800d1991044e0a7828d19ce09e464980190552339401b847b0916044a154cc93068e0aa2063c345018d08fe2cb803b0ee2082c0cd84d70ed9044e01c8cda818f1d541b540a58e7a0294069808f0226031c38c40f3833603cc2cb87b50c3208fc78c42a9800a31ca152c0a70c96112c124814b05561a4c1d6427587a20d4a122c257174a091a118c59104a108ae0de819a840b00642cc82a9055e09420f6c5a71fed015e7a5805682af16642cb8e8282ab0a340a7c231003216640a782ad04a104ee174827482730f14249412b8e921214142803a81db192412a86f304a60bc4152803a81c700641e687b081c300640008f6d0e6216cc11384cd00e30fec025404fa11e39e2020c305003200041b3834d01be012c7e283b6803316a42d08019009e37a4020804f003216a42b884b50256038402080ed07ae148c02780190b5212d403884b71a0a11fc10280e2825704ac02780190b5237aa020c04f003216a40208de28257013c00c85a90082378c0008139009e00642d4857101c212d2071c04f003216a46f040e195063792038c04f0b5200641f4404f80e2006402785a901c2035407683d70a46038c2d0871b013e368c2a68cf281c316a400c804f063e038403840e38032013c2d48071000204e406a831f01c32a0c7c8404f80e200642d285a9009e028c0538e3b0fd238d2028c37d0455013e00c804f014e16a40028d2f00a23a5c0548071070214a41b384bd01570f5c5a540518b52006403885230b69013e038800100a20e5c09c852300e200642d285a10b520014005804f1a6a117423f8d2880a301c400c85a50b520014005805115063a72028c0190b4216a40288a831a5a39ec1a3847f1d3501c600c85a50b520104748851f0146029c7188e8b00e2061474440718b52010400c85a51d221684746851f014638c40538e8b001639e422c809f00e20d3c1e583cd194e04c400281191a560b8c2a385451d1d01c62d48041003200042cb85a51d22147c0538e8b03da0eea028ca831d31013e00c85a91a66148c74d40198032013c2d280410dee01c402881df014e027c00c805f009e168402085990b2e0f3c2d6851d1b4e36cc09d83750e2e138c0aa80ab04ae038413c828d0c3e1a7a070c19d05ba093c0de82cb01c60bac6de86f9123902ae00c805f0b42014404f8041009e0f3c6d3859700e2077c1ba871709c605540958041009e147400c85ad027616942d08285051a0914361869f0d4a24ca03cc0051c0901c602785a50b42010478183cf0e090066020804f014616a400c81df013e01442d2807900e23f7472c4079809e01040ef8da71902074c0fb80e1033501c6020804f014616a400c81df0b4a00041e78d53199a3b0c0e98119201607dc01e828900fe01e2028c07100160f3c0284071809e010400585ac80a31fac027c0510002013c03884db0272148c2fd85b90c7101c60ef805101461694038804f00a2028c2d283cf1cbe00143f140719fba376a027c7f100a2029c25f841d03be01c4005804f0cd501c600081390a4617841ba855280a302ac02880a7013e16940ab807109d23712038c15700e2014405383cf07024044332415780a2029c2d2815680e3014405385a500e2055e18d83cf1c3d01c62d280a700a202ac0ab8071079e13a60058ed7009f0e040278f2a80e3029c04f8549001636ac29480710336038464241578b7205160028e1c8157077c02880a7000204e429180ab1c3a0dd468640ab814e01440ef8001027202ac29180051fba1522055c5a50fea0dd429340518b4a1684000814503be0f3c02881390a4602ac3f985a503be05141e7800100a204e429180ab000a35c41c08f2b08f6189a055ce2706ea344a028c145079e16940ab8a831c29013e0ef80a7013e1624095828d048a097c364801d0b061ecc1a9821b00a2013c0554157828a0f3c053809f0b121694002800b1506357c766812b051a0e0479586c90f660dca0a2c09f0b420e041b383d7028a19a42ba800509d10516795838106ce157c23d81df014e027c2c480a3204e16c4313851b028a188c808864e828b16a400081390a4605143f2815706a604ec1e681ef122916c6795847b0702077c04f85a50002189c2d88dc3027237222d8c1df07023cac23d843908a20d4c1df85eb0bda16c432a81748c4f058c7fd843886e7160c26583730435187e24589888a37000430f81390a3515d62d08dbf14e218b2038c3810a520d9c03887d70e99159e3138d448a530e042948f2a82af15d40ab856706d51fd60538f1c8fe30e04795836708f60f5c3f847f3800a35ba296c19f033a07dc0d0852d1f811fc621c8ffb07390f4e1e9835289d3168402084e91b691fae2d280411c151fa67cb900e8fcf) (ReplayFast.packedGroup 6 0x9ce026822300e639142c785ab0825088e0268e47040b0c2c2c740cd801a3902026c04d0b25018e2d2809f08ee018c1388213019a1d6433d41058b4a027c23b8271020a084a0fcc1ff07be088a026c04d0fe20bda0a3c5a500320e841ce84d9077e0d4c23a875102ae1a643c9405d8032000c250830507021e5c3a6845d040a01bc2498147081211d41a9846f0a620b7a026c59307d607e40398643093e100c216804d003201441b4836b04be01742318fc5088d0136201849f0c860134225846105c209ca216c07303f2104e201849f0c8601441b4897906d6097c05c842d00b90b862ad825e81e3191407880d684fb0f441aa41f98616164a0e7c00d1bb505de156812680e70bdc0bb80731c8a15ec727867d1c9a0b842da8e4080e705dc0398e2f05ee073c2c78e471c9a393c2018e4b034a362412d827c839f00fc726407382ee393418581f91c82114403984411c8901ce0bb81f908a20e54717856300e63624725825b0cb61a8c3d6878682ef164c17b85df039e05da181c68f1cea1fa46cc41cf8d1e073a151c06b1eea1cfa073c63f0b4a11dc0318271013e11c407386c684eb169416b413d872a04f20d2c51f08d2028416b8f2b09320acc181849b0f7609d402541778ae2177c2ca841307d605dc1519067034a003c6c58c471cb10a8e32584690b5a03f20bbc1770016375c6ed82a31ae905de053864b0a3e11a407e817701ae126c28b44138b4a104c00782d71ca5104e2ef85710b2a100c209459585ee16541bb83bf07120e7a2cac30b0b2917ae1ef8a868bc3003471845df8aea1f2216bcf2b07020b5c1b34413801e104a201c403083d086e1c9821a8713077c1c485ec8b6b121c54945b18e7a16b615e80d68837106c7294595801e39722c9c00f0b23002c6e8458f9c8216260068dce8af71f2c2bac03f05ed15c60058dcc8183029c0604529829e3dba07ac0f501a10bde17b858d0a5105560aa813a8aa73e9c17145498c8a0a34118454790d21be41df8f590cb9097632284c30c6508e61c081b786d2162425081b683f7162c1ea4091839641f412e809103f601bc11c454584da141a29ec6b909ad14ae3cc8f4c89af192c2ce80a7048e034c34e86e70625107e26b87ef00a214c41b54403893e126c24a85a508ce100c20f804a8a530bdc8188e328a4f192c39a45078492163c04742f785ee390a274c6430b29137e0068dcc899f13ec3b0448580960cdc56b442fa0ae0e0400c83150005108628384ff07260d4c21a8f5c87270e4c242430d9f021b9412f40f18e4a03c4267825e8117022c00e42b789a210820b4c64707aa119c23085db02d20ec2066c32b013e0adc1868793109e033215bc09f06563eec10980cd856e1b1426780cc884b155c3ec4421899a00721f6c5650e590fae0058dd485ef002c6e942c18e160b04216425f8d36137c350413585ee04d20b5c7b1203e0e04795851d00320fac12f87da82cf0d4423480b506a50166014846302d611a40b384e900b210bc212867706a9059e2308463024e059c08f80b50b2e0d520b5c50b02d6049c3c0811e81d30d4c1ac842101d10176210805c80e30fb4038452381c23cc228ed01f1e560fd428e451f88d2407228ec3eb06c605bc1a9435188d202841ac859908950bce1a882f289f3192c053852e876b15e42bd847886fb13e4216437b86fa1ecc1a9435188c20df421a830306a10bce1bd8739076a089c1fa82f286f710042cb835908c2118c1b4837b0d4e012a28dc4690cb113ae70b8e110d4a38521c6c12701ae14141c644e988c2089a271cdbd0df236e226dceff058a394a224c4690142112226bc4670c7a111a202c4c50dd11006200849b092a10141f583630dd60d4a200cad70936125420286eb044e10021dac739044e0ed2263c1e303be32aa25fc2371fd512f60718f7086e7131c2628372812b0e3c04a801c8807169431e85df0a7a1fba159c3810932415c21a8353043616640bb427588c6100c25b4097892a126c1c084bd009609d404b84690566030a25ec46307a512de2318ad2883f0dec20f835089330dec1a9841f883e2b5a249c4a1093112161c7804a886b00641ab436f880a118c3da836f06a904b62d2812c880b0f2c3b143fb82361da407543f7805a1b42179c42d00950946162825085cb190c19740c58702415c06286b284d30e0409e425189e21b6a123c25505ca0942119c1e30755089e280867883670fdc80f41b1836206cc01d4221811a0bca084c59f0c7e04248398285051200ec132825305d619ea109c2710ead050e31d87090ce9044e1ab878d06a903ce053814281d300642cc859701e6101407484eb089903ce00c85990c2103a611384cd009501b6036814f051208ac84b834d051a16642cb85a501d2095c121826905e2044c1098cb3196a32c463e86f3048e136401f8445195203cc6554213829e0a24036822b069a425c0cd81a102f203a2089c14f051a066c0d0811302ea32cc13e8cb082eb077c0ba40e9829e0a342d2819b034209e400c859904a61d2415c848514ce32cc65a8cb10d120fec38a8cae80db01b400c859904a60ae4503406d8032000c0a78243032e0a341428289003216642cb82330ea201b4074827104d2071c01d820b0412084c3a684350442112a21ac14f051a09e42d08485086a31dc0048ccc890b044c6744435890a)))) (q (q (q (ReplayFast.packedGroup 6 0x3d42018e1103420db47d88e148073031c00e84f90e8e11ec13c8039016200dc3458f110d4a3c5201cc5dd03d9007606f830b018e00740d7801d018e00e40e88d608073007406384031abe356c0438d5d007201ca043c6a5003a031c0438d630d0e11ec27c40878d4a031c00e8d2d010e33e412d852d20b209e420e868a803b001c06f80c7003a0b0206fc40105e60da41b583f501bd0c3605a85fc811f1ad43bc872c80e7029c32580c7052a13e41188d6108f609e41a28073011e356c4c48d5e858300146fa40b19e26262478b402389f2125405883fb004509ae2dc8e1283c3078400383dc84bf190c2ce423f89ee3792115c34d20a90746321849f0ad6107c2748019060a25e41b5859d06de097a063c0b7018d06e624f8647014e049c06b8027061616a4230830c82970e043d880c3000610ac02383da818f08ac0c881d1000e08aa04cc6f91d71008e27c849b092a029c2a984cf0372012c1c280990045023e05384e90c9608c427c8495064a0a1414480c7047e0cd41358637011e0bac2dd814b0b2e1194160423f89d21dbc01d823f0ce61dc4232833684570f841b9420b8076082c1154123850a0a2481f81230076099c1294373814e13a41e5837307ca341c1498dfa87cb00143708d4687970dcc52183e5000a0f2c6a343e59bfe0f2e2d4803e848b094c122825486e70dcc1cb862b016e0d8c010438b878a1e0a1b9c373014e3f2c32580a70a5e12541fd80b7079634a41c58c6a87970f740028c8d07171b8c23e4373872e06920c9c141052102ee01f8d368073064c7c1801900720b1c05d436f8aca183420440b78b520b5a048c0b70122000a160c3370c2906de230836e834715e41c54063820a018a09ec019036d03b60d180ec80ab0cd402a40878142021a073c13d01cd0aae15582c0858f118437541db8b160dca095cfa7025502be05380ae837f028c0ed40b1814e02c20cbc43508dd040e29a810280e7029c29382c709d213e43258073037e065a1c5c0a709fa0f2c39e4363a03e0f5c5184197832e0d8c1c5860b0ba90e2e1b1819b071616fc301859c87170e2c30b419786ce065c2de85c90b3a18140cd41978f4a18540cb85970b9d0f861cb801c87bb00146f041bf8d8a306c0df43cb8a7614521e1ca83077b064456043b380160ddc00781911bc50ec67988cd4874300647bf439d80320e0e2778f7e86ff385c0b98e1286f30254025437780320b5a188ca8300410816102831086831114705431f8016385218dc4870fc10c0e3ce837685ff002c70b4213801635f208ac7f90229076e5e7850d03b60b4415582ac8293027c67b41479a1e34544c48d12816305240588147042609c41a042e98016380a043c469010d041632481050f110b8e37685330e210b862eb830084730ba411c4169832203de007908e816b191c28485db0002006407b83bd02d20f2c22380b506ad0ade007873280eb01d4398409d813a4012152c0190f410a1e69581b31a65080600782730322176c100908e84eb18844d642738322088e0058554840b023415b41cf8b66020429141698c8e0f2429b8509039e00040b441558c92176c28480a70e7605520e7c5090e7617f4202817d8ac20ec20aac2ab03461b72070c3cd07ee0382030c3cd0b6601842d0807506a904ce1d18f6082373cc404f84828213001c6a640d9800e05f2066c1dd03aa05ec15c8257096503060ee80cc810f126405d405d851a15240ce809f01b2044a028c4891525013614a815480430084028834b00990146010804d1b9a0a540aa85e08043008402e80510a820bdc043800d09162a4c72e40879ba216d46ef405d80a215040288021009a0174043841b014e16c423480350a4e09e408484e1079e362c2488132812f416472a408780ba01440268e351c6238ec0538dcd092200d4293847f1c6d017602880210836119c2d8405185ee008402680511cee00743478e6680a30bdc010805d04ea0c0c02e8433013e000c1c08f2b00a21b2202ec04d04ea0c2c16b8f2b029e11ec13c801d1cca262473040518b06162c1bd804307a9008601085750a810086026802108660bdc13a803f1ce601443f48d9680a3027c2e98fa7070206f418f402185ee008401f80c08043073c17b805d00990076053852709f201440d283811e9a046c1b3801d004208f40378097010d0176102822300a2029c27c805d04e60a1c01f8e711f061bac05d4287807e0a4c6934273868e3cc40ef8273006239c2139c03f19461e7c73642238166399a099cd971b2226246ca405d8c920dfc180907d00ba0ecc20b8132840b00fc71e41cf8f9e396a0e6c3e5150d06ee276818082b7080c35685e707ca17fa0a3c27108d60a92084c1cf1cb103360ea82b914b6023a060c00d1bb901ce1c18073058e029c27c831b021101ce31e88ea80d7056c80a405d858e167c0538fa709f20304267849b06ce012c21185d103760b8a026c2f700e6013402e8e4f019a08140a38e4b1c8e393c2768b930cfe1be40e68e410bd628e40358a87081a0f0c1ee86d505fe1cdc35784530cad07363478e4e828f38bc13a8e4100d62a1c1eb83e11a360f145678379193503360268dcf019a0134039817f1c890176026858f04e6013417b807304460b8472586410b560b5c79587e9070236241b3828707ae01740e6823d028e030a170c2750b1d) (ReplayFast.packedGroup 6 0x60470641279d263a5474487d51525013e2a4804e80d70d7c06f404fa0323f7c02780210de20e9479887b70981013e093806b20323f7c09880210636052c2f5804e829713bc79e8f2482630bdc098800d1c2d04c615480de824f3f7c80c8021001a37c41548dee81bf003470c40db9cb60eac787406780ce3a3a039c1df00e5013e0068e28806f00dc00e85ef005e013c2f7802f006e007437e80df0bde00dc0538fa7005e06fc798812709f6140c0988159003a378c0df8e311b36029c7988ca702320a5432580db0896118405780950f8d049e00e8d9b052a029c7988ca71bc606fc71881190d7e02942bc83210262036e23d801d1d2609fc01a8e910d823a34352898901b6229206fc037003a17bc01780df1a56007437d40df806e00742f7802f1d2a037c71882c51b36029c7988ca71ed613cc80c8e8881bf3f8401bc127006e173201cc14b09a2044a01bc5ef02aa00dc01c812704461fc473d40398bde055406f830504720e0401c40df806e17bc0aa838101bd05b62be858b094e0fc2093c0370bde055409383811e561f9c1b341278bde055401b804d01e902f66f285211bdd00de2f78155006e07d42ed87390c920c0425e8201017a34a410b82031cfe32942f7862f03de18840f189ac817b17bc0aa8127006f00dc75580bd1c6a05b42b68d2e82db00dc05e8e351d56055409683631d2d02f601b82970b8900de01b81e102aa0a5c05e8397062102f614b803702aa02f40968e7b045a008205ec12d1d4100de0aa816d072e074418880a30a92182405181db091607b40bf8037057209e4126819f017a06520f6c6a903b734140e68df083a305b41cb815503470a5c188416d82da068c0e88d2d1d4215b401041d182da05540e7c04d097a042a0d1c16d035608fa0b6c155052e04b475080210e960b140268a351d3d05ae2a490191d423a7c010874b0cbd0556017804f02d6019c017816d0032028c718802f1d1605ac0aa416d9d12152401f8e9282d700bc37e80672032059600c85f080cf00bc7458e951b36019c74484ed088a3a442d28f7e80cf00bc74a80671a56080c0d587df1c61019e74a8e8b052e38c403382c509e228e474841278e7204b41c085db02760da41b385990abe049c1d3831502d605b40cf87c5032905561c18e88826f00fc744412f9cf20074847412d85ae006480c412b8b2e0b5a093c381054a000a086c1e31951019e2d28e3100ce0e8c1d540fd87a20bf207cc2c501f1029639e86d7024d00be0178fb6813b12741c6402f805e10cc16c81d1013a00d400680a51bd23cc41dc8c8a805f00bc04e80fd0146008436682d881fb027401786f107be03f4538802081fb000c01580a58012059204ec02f073502660f1837481031be42f44067879a3db42398482805f074401a81d106b600bc033809f2032152404080091a61020604e80e7013e406405284bb013203f404086490bb6002469a8f71048a1e9c4ab40fd9a6e0f9c2a6409981320f04074c2a91a31026671e856d1a6d019e04c80fd01d2019a052c0091a65019e33f81ab005e019c7518eb31b4238dc243900f1d5e04b42a98cad03de0cd408c81e3025e12a445d4067835600bc03380a50012406469940a5890e02042ed8009014a10f422084d90c6a406421e84dd09ce18846798b19162a1e9c634900f08aa058c0ea85e9078e0aec3a040818012406469c40679d4a3aac2ed862100ce00a41e681cf0b660eec040840680cf176c71a8d9f03de32ac263811900ce18c409588bf05de04ba033ce351b3e32ac08c8335025e22fc120877b0c5e08d440788b707920fdc45780671a5d03f604c81ab005e03f416c81370e2a094426f40fd81fa043409bc2a91c71043607e871504a2002405240fd9d4a38d41e08d2f07563cc4263409981321f4c2a480e9803217c40dc4099835600bc04c828d033e07dc3ef84de813338f47548da509e20b142228eb90b4a10ec2288f6b1eda32ca047c0a30a9100be32580a701d200bc3a2846901fa035c1be80cb0a021d9c14d84aa805f03a4017808f052a05540dc408f8d960a5408681ef011e0b1404c8ead195a368475887150232078c46285511385026616280a701320eac0f18caf026e28d426c873a81d300a40744137995e32c438a86aa81330b140538eb70c4214ac04c86ad1a6e17a4798854e821b38e40538e3d0782029680c8d18805f029c017850b00e203a439e8127014a068c08682c9026e0edc2af851483a3003c83a41b9801a37c20d7c3bf10d101c6285873d024e13140178463021a01c20d2d077034a423a074c3cd00b203a417641a5801e41da038c071076d05fe2768a3481170e04134846d011610ac04d833b047a350c3cb410b87020074795810b06cd053600c813a8217157c364858b0996160c08540fb858234f207ac381003a037e1b483670abe076c25340c78e9e0e7a058c0051c45007605880a7003a3cc406f82b30702118c23080af029a025416383648163037c0d2408783ba01ce3f681d480df1ad41f6836a80d3070c0c34039869e0d9c037808a803b037c00e402383ae01a407d401d803a0244063808702fe35840638087004606bc04380730071008e0638087035e031c043801d0372358406e84f90e8e356c23d82791312008c6af4087800a031c04381d11c2d021e002801d018e001c6fa80dd03ce)) (q (ReplayFast.packedGroup 6 0x28c79a8fcb00f102f61af818e8107020c00480bd0356003422184111a2d02f62ed80f5001200d427280b183de1e9c1ad84a9001a344468a8d0f0c42121c4ef40ad86be35841548d6280ff18fc2d2812680f3095c3d3817a80df19247d385d304620a141054023804601e41a5807f1a9a01bc6ab80b11a9602b46aa40b180de355c6aa8d090916286c058407f869635446a68d5500fe34246ab80bd0376352a05ecd570e2a0944058c1ab1a3902b627681811a1101fe6aa87d11aaa19246a681ab0bb6347407a8c6d03ba033404f81490206046468484a903de122c45d4079809a011e085838102763cac1a786c906f6132c02380c2804702b403c80ad00fe02c401180a31f96036a011c0210046037a058c1ab000a38340118dd0815b013405680bd00fe0ddc05881b3000a1c1c6488fcb029502f605e868f017a02b40d98005028a008c2b941458366008c0aa802080470b142788022817b02b403f80bd036600145418707004217cc7e58c98817b06cc33640ad815a00142dc8e08815b073c03f80ad028a02b40028e0f02b6388a056c5b9000a38ac3478e1281071914146819f033a06540d082f902f2093a03fc06f015a01fc05e8005010600842c380cd1f96323a041c0831c0501fe0268157000a01fa0abc00502ae2a0c13541578042028c0aacfcb021501be032806e815b17c400c8f71015904c63928647026211320a6c7a71fdd04de2318509061a05f40db413583ba1daa083c1071ee104c616f853902ad049e2ec859c8237165c2cd832e820f176403a40f580ea3dc206fc0051c19036e38383e8817b16e477c4075803200042d983cd00ea0eea041c7c11c1101ae01b8e8e809f01ac80c401180220134027801103ea03d2008c083009e019480c8011020e013c03290190b82003403fc07f1c41020e00880db03c2077c0418efd009e02f401f8eea817b02f406f40db81be00440f080db001a0d2c71040db817a036c027406780ce0812081c1350aa2040c37941078022013c7758549007e3bf206fc04f002201bc0f040db801a01fe01f8e0e8023013c03f801100cb0064521401180ca0d2c06d807f0022013c00c871d02ca0e0c779406788e60d22008c0db00fe028c00c8065009e017c0c680350022122c257845102ca008406f87e11dde077c03340118b0e381c5b68b7103be299c544817b057e00440d3829881bf148477640db809e01fc00c8a43006a01fc0518065009e036c0b280210696006400683831c2d036e0518487017a008421c8451003200341ac839d077e384c1b08e10817b00642f8804e815b0334036407f809e0194037c64900e50196027806500de006404f803714863a3a037c5491d26406409b4065809e00bc32485d7064640642e0806480cf13d41ac4065801a02f2027c04f003204ec027807f00de1a04125828d009e12a40518067004202b41628a6700ca3a2c25a874b1d52124452b40ad80ce07b2037c06700dd01fe027806700d601be0f081ed0822013c03380a30835019e033814d009d019e02780a300ce01bc03f86bd074101fe02780a300ce01bc0108e891dea1edc03f82110d020a24098407f80ce01bc02780a30d7a3bd401080191dde197c77985dd1f0101be037807f09da0e84027407f80de013c051806705ee1044033839a80df013c03380df014600641c1802080cf013c035801900de01fc03380e1079a3db42cd80ad08a21efc38f858680cf01fc037804f00d6027c03383a301b6332c3db852481b7028c08384f1058a28d404180da820f028c2c3808301b6060425784d9071211441df83ee80ff013c035806f003201fc07083cd1eda166c0568451001a1efc309407f813e019c208800d01461c1c644406f809e01ac04f8067003201bc70681df01063c3c25784511eda1c1c668406f809e01ac037809f00fe019a056c28d0586067415a8221051d01fe00c8f6d079a028c0068601079e38b4239811a80df013c035809f00ce077c00685f31932180423e811903a6068401e81f7033201fc173406b84221a0401983fd0bb217e40838569045d013e7ef804f00d63cc41a39019024e00842a4806f00ca05fc16281550e0e33740568ce0824f3f7c02790190042019403583471d563a9474b854900de02b4754406b809e40647ef802100d6049c1088681202a0684144879b02d611f4663416b9fbe013c80c802100d6049c1088681202a0684144879b08fa1302093c1ed1e620b140938a2f198d05565178cd2824f1edc669848d19b901ae3c7804f9fbe013c7988347203200840358127150613c42a48f31058a055451a87070761049e54181da80d7013c80c8fdf00422a0c7ef804f068e40640b5404f9fbe40640328549009e0844340901500420a2425481b90f3601ac09381d1034211f4667848b044501ae035800d05521edc64b41b98952008403281b9046a3a4c3ea8f31044508d61cd85b50fa5013e2a4804e82d705ac74d4223858a13c452b83af074627720dcc1b91d2907b61d28efe83c300bc74541db8e0e33620e8c707191d019e0178066815b13cc16287151462075c1eb85f503ee0d9c56480ad033505fe3838ce282ab1c1c66b414b88220082098c79b1989049e77a8f0f0d2a3832027d019009e049c0988fdf00421af43db82c5029628d47988cca82973cc46674131a032013c7878fdf0d7a) (ReplayFast.packedGroup 6 0x38604e82b681af003c6de40c784c21b6205dc5a304c207240c44085911209bc822863f004e16a405d8084807302dc00782e9001e00e406187028073003c2d4809d008a00e4013863f111209bc82280850e6602ee15a830b070202ec3b24039813a172c06b809d001e16a40228039000e03841c087b120ae0efc10280c681c33bfc77d853f09b628e201cc5a9013a01140518fdf02120e0401c905681af027400785a901ae0b5c77540d7813a002c6488e230f46387a04ec00f01c2039c04e8fe1003e03a204ec5a90c96038402280a703d602bc32581030b52141c13080d70076029c0f5846302ba0e3c04e83928207099c4c340e1801e170c00e8701001e00742c880e7001e0074022810301c232043678db681c3041400e800f01ce16a4070850704ae192c05381eb08a201140838f530201041e2d4850704c2099c32580a703d6118c08e803b0efa05741c985030731040e00e800f020a039c2d480e10a0e095c32580a703d61144022817302050416073801e81c3003c05385c301ce007402280e11cb23c346dc8ccd058a3dac00384f31aa6406477840e1801e00742c8800f0b52141c12b864b014e07ac22885c301ce007402280e0820704047a98db520b236ea080ccc920b2333a070c0e11ea6197437c8cd0803f16a400f40f7859e05da02cc0a70c9616a402c81ea81af029c325828b01ad039e0538f3101cd03d625b850301720e4c13e40ed807604a403440e98b52141c12b864b014e07ac22885c3003a15fc00382db0cb503866dc84e30cb9035e166825481ab072c7ca87230cc2006c24782af067d033e2478390803f072c7ca83950cc2123c00f40b58c8e02d409b851080830fe402090188037061c330848f003502a639582e30de901fe24b80b907e604942148352808b01140c8807f0d2e16a400e80f680ff01140c880cf0402019406b9013004201fc00c8f31078608040c88065021a3d848108e9a80ff035c06783bd008a06441008065202600841c1804503220804054818d01aa19245218e9b03fe075c15c825304c601fa06bc191019e003c74583b3008a06441008e8917922f14032805f020a3a440708021208e29c43f084b9081a12c42a5845701ae1eaa070c1911fbe019206bc0651e6204ca067c0a10089033601485db06e1032e6ae86cf18dd0286324804c808b011405080cb1e6203a2065c045019603a42d484690ebe257c21382e50142406400e810101e9032e02280a104e63cc4022801d031a0694022846901961c3c39e82731fc2028406b85570a2e14d406782570b42008426c801d01c204d41d580cc81970114065837d0236040a065c0450e8a0df4234873d0c960284065876701da089a07ac51b06a2109c07a40e1801e0382081c3cd02ce16ca080c259060e0f5207ac35112ea1122076c38f07920d4a070cf5b01c103a602280e7803a036600780d881c33d5466440cd99b2128c789404583220112031c477020218fc138868500c5010e1c08f8306ce3cac1ff804302de0f4c24240c58c361772026c26d013e0332022c007008a1794026818d0b52027c12e826d018a1dd2066c4c304a502b60e583950b01013606685a9031a027c12e826d03161dd40ec804d1e623f2c0568d6a819b02dc06f80cd2026030c17b84f1058a28e418f40df801e1c0a06dc00b1c4503362d482a30359011607b8065025a019480980210e96011406d80df058a033206fc2a1073d036e7558a831d41033608681d4818b3dc4026c1c304da062c25f81f1009a0ca40c940c38b520a8a05ec01d02d9029600e80a48177007409e4059879a0162020c739008102c600e877680eb038403a408f803a08e2041c0111cf9008e0b8802280230044023407f86160312032c0651a0a011c2874065800e011c1ee405d8c8a0c02026c09f0499011e02e802300ca011c026828080cb008c03f805d8106011c026802300ba00bc37d405d8106011c322828d009a023c03280190ee606740cf8f8103ee083c307869d095a132415a805d00760d0c15c81d6811f020c04780468107008c0028433001201aa03fc01d050101ae6f3801d1bc501961468645048e09542e0831305a61a74256832b065a083c2648309094a1e542af85c70c35011e01180831a5e0194696806b1a72011c69580511a0901ae01180ba80cb008c0418d2f1a6e01ac2f7828700ca34e40d580e880cb01947d3807e8107008c02380050012378a035c02300d600bc0238d2a80d7008c017806b008e06ac74782931d1101ae0118047005e3a2c7188e8f00d6080c0738e910fbe3a5404187c11d11020e324802f0106176c1808e8c810700bc035809f1d26075c15c82c51d2a19242ed82448047008c03cc64b014e01ca011c02300f2020a056c3ab1a3d01fe03f85d90c9201940378529050a082c19a82cb0e920bc407687bd09fe10841c984791a86162c3ed408380120a7a03cc02300f200d40418645051a15243b9814f05ba067c0ce8323041e06f430784ad0c5211ec1a1826505d61f32041c0350106002405880ad0042028c7e5814c8163175c824852904f2003468a8487028d020e0838009029901e601a802306b6020c03c8645051a15243b982dd033e0c8c10c831d061e12b434e8629049e1e2c19c84250cce1bbc2ee4079806a002404184e500f202b401080a31f9602c203cc0bd0042))) (q (q (ReplayFast.packedGroup 6 0xe46fe8041015d016e7738ee9006200e433182971c9500c602d8ee9006202840e680628153023c77340a19dbe080c7e0837507ce023425e8ec280b73b5c00e805a811b078c65f4077803a1064761406380ee02a475d80631b52028404640a98152018c3f48da881533b34050c5a507b23aec00e808f20ae3b247678451095e37d2046cecd08b202b2031c06300ef02a4764406380c63b3406c8ecf013e01dc7658df50916262413c808d1da23e9415c80a114ce39ea03bc51900ed036603180a91d92097473d809f011a01dc76883811e5611ec5338439087a0ae422884d9032e0ab2046c0a91d9a023414b80fa811b1b2c764867d011a11146d440318b5200c2056c0ad0871023617b82c503aa07640ef808d1cf5005e3258507002e07aa06bc0050071002e002800b0071033e0e081c70335032e0da81c10196067482d834d051204a204dc661028200ea046c26d208900e601c818301ae34ea01cc08d030634ec06c84bd19ea31ac04d80cf09aa00e204dc4bd0c9a266c04d806481b3407c06b873907ea05bc21740d79a7a02343f88d3e81ab037402340cf819e035400880650322351206ac0151a8a079c00a81b51a89033e00e829c806707040da80cb209609b4019408d803a0232066c01d019a033c023808c819f033400e858d011902d62eb813104bd01862d085db00c202d2066c01504e5032e0da8188809f013c02340c9803a2f040078c7e815f00347614033872207cc019875a815b12246fa40a9803a01da044c0671d8d01760048182807b00540c8908e805b00247988d468053176c016802900ea000a016c03d005a37840ef80a8807b176c0fa80f31be637dc01e805d1bfe4264220403d8356373c324805f005a32346f08df903be2d945b480731512103c31281a9034e0afc15d8119064e3cdc01e86b1078e0222016c5db019a32340f180a1035635e46e780ad005a03241df8f36815b033464681e30153341c3908df3013b06cc1ba8dfa812f1424323801d089e144426284ab0af205f2048c06b011b060c69d406b801201aa045c227073102160068df880fb07943cf407787b23aea035c0051be5019e0068e0080b700247614037832200da02bc08d004a13cc1628056806f019c01b8015025a019201bc06700b601ac0228015006e1fc474d406b80ce0054810806480d30a5c0104057822e015a033c01502d1016e00a800f001601aa00bc257002d0126057846308c20de201cc7b120ae04b4045403183961c8c1ca82b10159005e2288742802b005c00a85a90be100ae3248038802f005c2d180c70396024402280d909a6035200bc01704de1dd482281d9005600547d685a70c9201140c680070062031c3b280690efe019c7b082288063005c82480148057063400a801704de01242d38173208a1dd411b8215004e00047d6809d02a2023c7f58ba70c3a03940a1813f0d2211cc37785130aba156403e80d8802f16a400b801500560634018805b031607647b085ae8063005401580170c92063403b80c7031606240ec806902520b3c25980311ec2002c1c185768063005404e8f6100623c7a03bc0150056005c0c6805b8c92031c0c5818900b601a65d384bf06520a44127405b825207a401cc2cf00d1005e00b8015005619fc0c581d91ec2002c1bf4017802a00ac0b9803900923cd404e8045018e062c0ec8129002e032a01cc02b002a01240c580c7025200e2024c649059e0a2c1274039802a05cc02d402b802a095c133826100ee00ac07680390092011417f831f0426116432d84af09d5012600a864904ce098401580ed059e01a4024803900ee095c022808505ae033a042c2d7010a025c79d8e6f03f2396204bc98f012d021679d8e7103f2396a034c5d7015101264bf802b809201dc12b809d008a00ac03480d7002e021206bcc830d9e3702034c0690092035c03b40cf801e0e0c6c5409788b2061404b406984c2099c00a8045007201a2065c04501963d846c98331190d032e0078f61199604e472b402b809201dc1308267002a01140c680a31fd20b4406780d7000e032c0158291062e045206bc015013a011400b8521001e333c78583b91e09033e7f4828b00d300ec0e180cf00d1021617b800f198a116c778407784c20054133807701da00e4024809d0b96021400a809d0165021604e80151e423c6c78f81ff1ec22cfc83640398c920a2c01c40778092016e04e8045001e002c64880170d9e3be2024ca43002900e639386288067162c075401787021ec482b81130a6e07ea00ac015002e00e42d3826f031622243c88048802f005401c85a905ae00a41e68045013a16a47b68731099a043c06480e1023e03fc0888585076a0e1c046840a802b005413780db008a021482287750f2208dc17a813f08a2037c3df8592802b00e404e80450136011400b80d7008a005c01c8015000e09ec007800b01d10056022809d002e00e400a8045000e016c67b401781b600e407380de802b16a4016803307fa0a5c0af82d506ae157403b8017002a006a073c00f000e002c0d580e701d235441168d1c81d340642c3822d1c11039e0738d530c0e3472073c03309b20d02070c3a91f8a0d54088835880933db43988049002e03fa06dc09d01b6027401c80e10356002c0d98e1d045a375204dc5a90e720e040969057022619c4268815d0135) (ReplayFast.packedGroup 6 0x19a00ec0b90ddd006e01a800c802f003400b801d003601d484b83a32011006e06e800c802f00745e080370036018c00b82930049006e04f801780360e5c00e8017196e078c1ba803901ae0eac0388e408037005c00e8063196e078c1e2908303a5005e00a801d0265003600e800d0a56192c04e803700d616a40268507014e095c228801b00ee369c00b8067037e39047a98041196d006e006801b019a0a54325806b0b52029c228850704ae14ac00e802701c2016403e80791e120a4c778407d80d6007400685a90a0e095c29582950c96029c228802701c2016400d80cd1e020a4c776407980d6007400685a90a0e095c29582950c96029c228802701c2016400d80cd20b23c2c1498ef2804f006c0668027003a003429580991e11006e00d806a804f078c006852b0c9601ac02685a90a0e095c0538451003a0a5403e854720b23c2c78783b906ea009c03c8d4a80fb00747818db50e863d4c78381bf1ca901ae325801d001a01ac0398e8c80d7192c006806b00e6037a035c01d001a038c1d18c03006e0074006806b1d8240d4071847d199501ae01b852b003a01ac0188e9101c60304666406b8c4216dc00e821d00d6037c14a8e9280d7077c0ba86510bd10036006806b0b1a011a03cc295011901ae00680450037015c00d404580f200ba00dc1c10c9606d4065834d003609b4051400d80d616a400680db001e011403e8081802e019a03ec64b0d96035c036cf3d0ade13641df841501a211ec4c6406b801e01ac031800d001e00bc042807d01ce0eb2035c00d008a003c02e802f072e035c0ef83ab00d61884040406b80e2391a022c045005e00542e18030808b003c018863d00e50036295800d07c60034022802f002a31fa022c00d03be01ac02280c100aa32f2035cfdd0bc5003603685a90a56025c3258295009a141c053825704ce1144074800d1ea603940df806b036210c40ec8e270a8e38aa074cdc71b9241646e540e59cd239c482c8e6e812f01b42d4864b0a0e029c12b8451012e339402b80091ad9025e14a852b01ca33b482c8cea80db14ac01780e30c96030467581df1fba321c036832e804f0a540134023804600e2013c0f3012e009c02340e7803a02c602b8006815b02c405640e58012015c06640e380ae011a070c101199901ae166806a81bf007409740db801e017206cc209041a00ea06bc06301e6019a029c01d000f001c02940b1803a0af405840d586420562035c28900d502d613680ca8003000405a40178002005a062c001043d025e0008096805b0004016406f800201ba043c001010d01ce0008072817b000409140af8002091a056c001050502a60008756814f00040f540a380021df2050c0012031022600084b280d7000412a40678112000476d806700c601ac763800900723f7c1af8e4e80d718ac033806b1db5019e0338ec7000206cc772809f1986406404c8038813f00047b8406b80c60a5c5418e4e804f0004013404988d20122015c3290055001e003806a813b14ac155409b802a018a045c001049901d60008f3101a9015e0008f3080ab0024012c003004a00e2001c001000501466fd81631bf1012e0088e7880530cec19981f10dfd006600a8191005d002e2c680108003012c02a80370146163c04580370032002c0008a430052018c00680a680530144000800b011600dc4dc802880a30004005808b006e13bc031800d00510006005808b006e000427880668003000401b809f0136014403a80571b62046466140578016022c01b8057138e189202bc08b006e04644e38c8c80a3026c005803700c6015c08c809d00a202846464051811600dc031805100150276005803700cd026e005803701f2019a02bc09d0017000402a8037013e37cc6d3800b1d8e015c03180750151002e00c8f6f000301540458037013e006404d8df31b4e02b403180571d8e290c0058139196e2d0c0004057827232dc02b80d6815b00dc02a809b011600642ed8ec70f7e11447b680a9846632da04dc03701361ada04ec0370d6d026e04580370032003404d8c8d013a018c0508e011486029e3668dfa8143015c390409d806e003404d8c8d011600640148f6d1c0211443df409b801a00dc09c8063005208cc7004055806e028c00c80550136023c726409b806e028c02a8dcf0116006424590650871015604d808b006e01546468625013a04e4050409d83c600e404e839d00c50286096806280ab026c00c800b011e015204dc08b006e006404d866f01c60e0c031409b813e00641c09057040a002a045c04b014e00dc6fb8019001a0b5c75e4055825a1ec405e8b5920ad012e05385430021000604f80a300022a641128f4702a6015410a40138242190c18085a9014e099c0f5803b08c607140c3823b00261d4c025808b0732156c281850502c2031203fc43f00fd02363ae85a9014e3e9c3a38ea71e620a9c04d4089803a022202dc68b0d1a194c36984368063106476180311dc60e0480885668063106476180771dae016c0188a8300c500c620c8ec306163b7c01885ef025a12f401c8217011a07bc272820304e9016e6fe8e4b000a0a5c01c40319bfa00c420c8ec30b52016c03181f50015016e00e8ed70a4202a2020c6490b52029c0f584611d4e031c07a80f701d900c601880771dad00c6018806301863ba2018c05b0062)) (q (ReplayFast.packedGroup 5 0x16a475e801d00c60e0c7208297000d009e115800b002a009c00080151d7a007479d8062804f25fc72040258002012a00ec001003a004404f80a1069a00ca00ec0a1000d006e3248072801b000402f80a1006e006c00e800d0022018c0128ec517da2fc473c8057196e077423e817b03aa069c077825705720bec044808b01520a64033827900621e1454386890bee081a012c001001a0044050803700c6006c1af8068801b006c01b80a1001a018c0128027052e3cec7264027890e1f8414b8588804b028401b800d00c6006c14b8fcc803b003400e8057003600dc0508063052e007c2d483831c8d0076000801b006e02840088063003a3afc14b83030041007600080a1006e0044031801b052e0084277897b000200441818ee0803700dc050801a801b000402b8011069a003200dc001003600942d4800d00390096000801b0022007676c80b300c5006e000829700ae006c2d4800d00c632e4722838b00cd003606381b5001a1a0c1c880d9019e066200dc0010022020c0108cb90f6e019a00cc63f00e5005e01b8ec48027028403240038086000a006c001016a0042005c00b0003004c02980370026005c02b800d0032006c00e80670c8e00fc17080011d0900760098ca50a561e8c018401b80ae005c0098019194a078c2958031001a018c06b81af017d0066009852b0062003400c806301ae02fc37c83bf0f71006600981df002e0e5c14b802100320eac03340198c9600341708013002e00fc02b800115c2330200bc0170a56015c2d480290a8a099c00d80190075006e2d480130062003401580808033024c0e18390802f16a428340018a560034000807f01e1004e006864b0e8e004c05e8013052e011a009c7470512003414a864b01aa005c0278047202a084400c801b00f608f400990971f8e186c1a2872f0ab6105200dc64b01590066006806f001a175c5218017008e013c3a38285052a192c05185a101c6117c39480a509f60254024821a802f032c3a38289001a0a14133820a802716142be85170149003600d80d304921b7c00e80170032018c06483df001a2d2c009802d1981004e00b80250032032400e80630c9601b401f400d803600947f4800d0026167c29e40138c96006c00680d3004a0b3c7f480af0492168438784d70d76004c13b4025803a177432583010019007600b800f003a00c4012801b0492095c06982b90c961d0c51c845109b24242012c01d072e003403380d700c1007600d824904ae005c137904d005d006e00b80450036007c006401b801a168c00a801b0a0e099c12182570c96029c22880bb0a5600c4090809d0fba03f418c801d0e86) (q (ReplayFast.packedGroup 4 0x66007800b0002004c061809a802f003c0058016802300440078057003d00460078015001600e4185801080030004007801500161204007800d0b52023a009c00f0b520034047800f002a002c0508090801f00dc000800b0026018c04180650346002c83b400d806e00640078065001a04b400340198002003c00580191d0e3a1404180630376378200cc00b001e3a14006800700ca07d401f8062801f003405b8006801b003c00a835b0016003402e400f801e000403280a1052e008400580831d0a0c6c0314017802a0152008c009000d001604780068007000c002806300221fc400340038002001403181df002e3b4c0e9800300023b540fe83b90189000e0008011000e077c00c80311fba36ac1c0800500c6000c1b380ab1971005e00080190062004400381df0a323f746d540058022001c18580190062028401c8011000e06cc0ef83cf002e14741df800500a1005e00880070366077c6d68daf0256005a008c07306b61914008401782c60dd41df87a9004500460038009001a008a003c007007a004400c8024802300040038011007a3af4012801b00ce009c00e81dd0062075404382b90c8a0d7400b8257011609e419e805a8037001c01e801b0049009e0008007002202c200ec001000e004465b8191194d001e0008015004e) (ReplayFast.packedGroup 2 0x6e002c001800f0b5200340478007001e002c00a800900720a5c007800b0b520054006800102e6005a000c001001e002c009809b06be0014008800f0016004c04d80151c8e326c1dc8e48802f00640334005801e16a400680170009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31970 : (runProg 6 (evenMask 217) (s31970,get4 s31970 0) p31970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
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
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h85 h89 h98 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31970 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1163 21),Z5541,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2021,Z6434,Z2021,Z2021⟩,⟨Z2815,(R Z7331 u75 75),Z2815,Z2815⟩⟩,⟨⟨Z356,Z5001,Z356,Z356⟩,⟨(R Z1381 u25 25),Z5792,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2197,Z6908,Z2197,Z2197⟩,⟨Z3005,Z7497,Z3005,Z3005⟩⟩,⟨⟨Z650,Z5184,Z650,Z650⟩,⟨(R u32 Z1577 32),Z6068,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z7051,Z2332,Z2332⟩,⟨(R u54 Z3175 54),Z7783,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z924,Z5368,Z924,Z924⟩,⟨(R u98 (R u68 Z1848 68) 98),(R Z6278 u75 75),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u112 Z2476 112),(R Z7182 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3514⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4764,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1209 32),Z5597,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z6592,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2841 54),(R Z7381 u75 75),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u65 Z441 65),Z5068,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1431 32),Z5832,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,Z6943,Z2232,Z2232⟩,⟨(R Z3051 u115 115),Z7545,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z680,Z5224,Z680,Z680⟩,⟨(R u32 Z1629 32),Z6134,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z7076,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3235,Z7830,Z3235,Z3235⟩⟩,⟨⟨Z989,Z5415,Z989,Z989⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6320,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7209,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4850,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1247 96),Z5704,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2113,Z6644,Z2113,Z2113⟩,⟨(R u113 Z2930 113),Z7414,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z497,Z5099,Z497,Z497⟩,⟨(R u21 Z1481 21),Z5861,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2260 48),Z6969,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3099,Z7601,Z3099,Z3099⟩⟩,⟨⟨Z738,Z5260,Z738,Z738⟩,⟨(R u96 Z1655 96),Z6174,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z7101,(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u68 Z1025 68),Z5462,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u54 Z1927 54),Z6351,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2669,Z7268,Z2669,Z2669⟩,Z3741⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4901,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u89 Z1335 89),Z5745,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u98 Z2164 98),Z6708,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2979,Z7468,Z2979,Z2979⟩⟩,⟨⟨Z588,Z5142,Z588,Z588⟩,⟨(R u32 Z1534 32),Z5930,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z7020,Z2305,Z2305⟩,⟨Z3140,Z7621,Z3140,Z3140⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5293,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6238 u75 75),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z7150,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3434⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5496,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1990,Z6390,Z1990,Z1990⟩,⟨(R u54 Z2749 54),(R Z7307 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4743,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1180,Z5562,Z1180,Z1180⟩,⟨Z2027,Z6444,Z2027,Z2027⟩,⟨Z2822,(R Z7366 u75 75),Z2822,Z2822⟩⟩,⟨⟨(R Z378 u4 4),Z5056,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1397 89),Z5809,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,(R Z6917 u75 75),Z2204,Z2204⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7531,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z663,Z5191,Z663,Z663⟩,⟨(R u32 Z1581 32),Z6092,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R Z7059 u75 75),Z2338,Z2338⟩,⟨Z3191,Z7791,Z3191,Z3191⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5376,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1853 68),(R Z6288 u75 75),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2480 112),Z7189,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z5643,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6600,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u54 Z2853 54),(R Z7393 u75 75),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z459,Z5072,Z459,Z459⟩,⟨(R u96 Z1445 96),Z5837,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2239 u75 75),Z6951,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3056,Z7550,Z3056,Z3056⟩⟩,⟨⟨Z697,Z5233,Z697,Z697⟩,⟨(R u96 Z1643 96),Z6144,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z7082,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3251⟩,⟨⟨Z1004,Z5423,Z1004,Z1004⟩,⟨Z1905,Z6326,Z1905,Z1905⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7219,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3660⟩⟩,⟨⟨⟨Z281,Z4858,Z281,Z281⟩,⟨(R u89 Z1286 89),Z5720,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2131 u97 97),Z6660,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7419,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z506 u66 66),Z5104,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u89 Z1498 89),Z5865,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2274 112),Z7003,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3104,Z7605,Z3104,Z3104⟩⟩,⟨⟨Z742,Z5264,Z742,Z742⟩,⟨(R u98 Z1749 98),Z6198,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2405 48),Z7106,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3333⟩,⟨⟨Z1030,Z5475,Z1030,Z1030⟩,⟨(R u98 Z1951 98),Z6367,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2673,Z7287,Z2673,Z2673⟩,Z3761⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4909,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 Z1339 89),Z5750,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u98 Z2171 98),Z6887,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2987,Z7475,Z2987,Z2987⟩⟩,⟨⟨(R u68 Z606 68),Z5146,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1548 96),Z5950,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z7026,Z2310,Z2310⟩,⟨Z3151,Z7631,Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5305,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6243 u75 75),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2437 112),Z7155,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3451⟩,⟨⟨Z1138,Z5501,Z1138,Z1138⟩,⟨Z2002,Z6398,Z2002,Z2002⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7314 u75 75),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u4 4),Z4755,(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨Z1193,Z5577,Z1193,Z1193⟩,⟨(R u48 Z2039 48),Z6572,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2829,(R Z7371 u75 75),Z2829,Z2829⟩⟩,⟨⟨Z383,Z5060,Z383,Z383⟩,⟨(R Z1411 u75 75),Z5814,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2209,(R Z6925 u75 75),Z2209,Z2209⟩,⟨Z3032,Z7536,Z3032,Z3032⟩⟩,⟨⟨Z668,Z5208,Z668,Z668⟩,⟨(R u96 Z1601 96),(R Z6108 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R Z7064 u75 75),Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7804,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u3 Z942 3),Z5394,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u98 Z1858 98),Z6296,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2484 112),Z7196,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3595⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4783,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1232 96),Z5652,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z6608,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2888 u118 118),Z7402,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z478,Z5089,Z478,Z478⟩,⟨(R u96 Z1452 96),Z5853,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6956,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3074,Z7555,Z3074,Z3074⟩⟩,⟨⟨Z719,Z5243,Z719,Z719⟩,⟨(R u96 Z1647 96),Z6158,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z7089,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3261⟩,⟨⟨Z1016,Z5429,Z1016,Z1016⟩,⟨Z1912,Z6338,Z1912,Z1912⟩,⟨Z2647,Z7226,Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨Z289,Z4878,Z289,Z289⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5728,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,⟨Z2959,Z7453,Z2959,Z2959⟩⟩,⟨⟨(R Z511 u66 66),Z5127,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u89 Z1511 89),Z5869,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z7008,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3115,Z7611,Z3115,Z3115⟩⟩,⟨⟨Z749,Z5272,Z749,Z749⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6208,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u48 Z2409 48),Z7141,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3340⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5479,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u98 Z1963 98),Z6375,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2677 u115 115),(R Z7298 u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3826⟩⟩,⟨⟨⟨Z336,Z4926,Z336,Z336⟩,⟨(R u89 Z1343 89),Z5775,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2178,Z6894,Z2178,Z2178⟩,⟨Z2991,Z7484,Z2991,Z2991⟩⟩,⟨⟨Z622,Z5160,Z622,Z622⟩,⟨(R u96 Z1558 96),(R Z6038 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z7038,Z2314,Z2314⟩,⟨Z3155,Z7773,Z3155,Z3155⟩⟩,⟨⟨Z883,Z5310,Z883,Z883⟩,⟨Z1826,(R Z6259 u75 75),Z1826,Z1826⟩,⟨(R u48 Z2461 48),Z7167,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3456⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5505,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2010,Z6415,Z2010,Z2010⟩,⟨Z2795,(R Z7319 u75 75),Z2795,Z2795⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4760,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1198 u85 85),Z5582,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),Z6580,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2836 u115 115),(R Z7376 u75 75),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u68 Z398 68),Z5064,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u32 Z1424 32),Z5823,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2223,(R Z6931 u75 75),Z2223,Z2223⟩,⟨Z3044,Z7540,Z3044,Z3044⟩⟩,⟨⟨Z676,Z5217,Z676,Z676⟩,⟨(R u96 Z1605 96),Z6115,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,Z7068,Z2346,Z2346⟩,⟨Z3229,Z7819,Z3229,Z3229⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5410,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1873,Z6313,Z1873,Z1873⟩,⟨(R u113 Z2508 113),Z7201,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨Z263,Z4808,Z263,Z263⟩,⟨(R u96 Z1241 96),Z5671,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6628,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2921 113),Z7407,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z5095,Z489,Z489⟩,⟨Z1466,Z5857,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6964,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3080,Z7564,Z3080,Z3080⟩⟩,⟨⟨Z724,Z5256,Z724,Z724⟩,⟨(R u96 Z1651 96),Z6166,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z7094,(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u68 Z1021 68),Z5453,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1920 u97 97),Z6346,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7262,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3733⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4894,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1325,Z5741,Z1325,Z1325⟩,⟨Z2146,Z6696,Z2146,Z2146⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7458,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z522,Z5138,Z522,Z522⟩,⟨(R u32 Z1522 32),Z5883,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z7015,Z2295,Z2295⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7616,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z773 u75 75),Z5287,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6224,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u112 Z2429 112),Z7145,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3395⟩,⟨⟨Z1095,Z5487,Z1095,Z1095⟩,⟨Z1978,Z6380,Z1978,Z1978⟩,⟨(R u113 Z2719 113),(R Z7303 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3832⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4953,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨Z2185,Z6899,Z2185,Z2185⟩,⟨Z2996,Z7492,Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5174,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),Z6046,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z7045,Z2326,Z2326⟩,⟨(R u54 Z3163 54),Z7778,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5353,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z6266 u75 75),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u112 Z2472 112),(R Z7175 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨(R u21 Z1149 21),Z5534,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2016,Z6421,Z2016,Z2016⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7326 u75 75),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3886,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u21 Z1164 21),Z5557,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2022,Z6436,Z2022,Z2022⟩,⟨Z2816,(R Z7362 u75 75),Z2816,Z2816⟩⟩,⟨⟨Z357,Z5007,Z357,Z357⟩,⟨(R Z1383 u25 25),Z5794,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2201,Z6909,Z2201,Z2201⟩,⟨Z3009,Z7498,Z3009,Z3009⟩⟩,⟨⟨Z651,Z5185,Z651,Z651⟩,⟨(R u32 Z1578 32),Z6072,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R Z7053 u75 75),Z2333,Z2333⟩,⟨(R u54 Z3176 54),Z7784,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z927,Z5371,Z927,Z927⟩,⟨Z1850,(R Z6280 u75 75),Z1850,Z1850⟩,⟨(R u112 Z2477 112),(R Z7184 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4765,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1210 32),Z5603,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z6594,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u54 Z2843 54),(R Z7382 u75 75),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5069,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1432 32),Z5833,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,Z6944,Z2236,Z2236⟩,⟨Z3052,Z7546,Z3052,Z3052⟩⟩,⟨⟨Z690,Z5227,Z690,Z690⟩,⟨(R u32 Z1631 32),Z6136,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z7078,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3236,Z7837,Z3236,Z3236⟩⟩,⟨⟨Z991,Z5416,Z991,Z991⟩,⟨Z1899,Z6321,Z1899,Z1899⟩,⟨(R u113 Z2552 113),Z7211,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3654⟩⟩,⟨⟨⟨Z275,Z4851,Z275,Z275⟩,⟨(R u89 Z1281 89),Z5706,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2116,Z6648,Z2116,Z2116⟩,⟨(R u113 Z2933 113),Z7415,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,Z5100,Z498,Z498⟩,⟨Z1482,Z5862,Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z6970,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3100,Z7602,Z3100,Z3100⟩⟩,⟨⟨Z739,Z5261,Z739,Z739⟩,⟨(R u96 Z1656 96),Z6176,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z7103,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u68 Z1027 68),Z5463,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u54 Z1932 54),Z6352,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2670,Z7269,Z2670,Z2670⟩,Z3758⟩⟩,⟨⟨⟨Z308,Z4903,Z308,Z308⟩,⟨(R u89 Z1336 89),Z5746,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u98 Z2167 98),Z6710,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2983,Z7470,Z2983,Z2983⟩⟩,⟨⟨(R Z590 u4 4),Z5143,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1535 32),Z5938,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z7021,Z2306,Z2306⟩,⟨Z3141,Z7627,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5298,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,(R Z6240 u75 75),Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z7151,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3436⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5497,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1991,Z6391,Z1991,Z1991⟩,⟨(R u54 Z2750 54),(R Z7311 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4749,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1181,Z5563,Z1181,Z1181⟩,⟨Z2028,Z6446,Z2028,Z2028⟩,⟨Z2823,(R Z7367 u75 75),Z2823,Z2823⟩⟩,⟨⟨(R Z379 u4 4),Z5057,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u89 Z1399 89),Z5811,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2205,(R Z6918 u75 75),Z2205,Z2205⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7532,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z665,Z5192,Z665,Z665⟩,⟨(R u32 Z1582 32),Z6100,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,(R Z7060 u75 75),Z2339,Z2339⟩,⟨(R Z3205 u118 118),Z7792,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5381,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u68 Z1854 68),(R Z6290 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2481 112),Z7193,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4779,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),Z5647,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6602,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R Z7394 u75 75),Z2865,Z2865⟩⟩,⟨⟨Z471,Z5077,Z471,Z471⟩,⟨(R u96 Z1446 96),Z5848,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2240 u75 75),Z6952,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3060,Z7551,Z3060,Z3060⟩⟩,⟨⟨Z702,Z5234,Z702,Z702⟩,⟨(R u96 Z1644 96),Z6148,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z7086,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3252⟩,⟨⟨(R Z1010 u4 4),Z5426,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1906,Z6328,Z1906,Z1906⟩,⟨Z2628,Z7220,Z2628,Z2628⟩,Z3684⟩⟩,⟨⟨⟨Z282,Z4871,Z282,Z282⟩,⟨(R u89 Z1292 89),Z5721,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2133 u97 97),Z6664,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7420,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z507 u66 66),Z5110,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u89 Z1499 89),Z5866,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2275 112),Z7005,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,Z7606,Z3105,Z3105⟩⟩,⟨⟨Z743,Z5265,Z743,Z743⟩,⟨(R u98 Z1750 98),Z6200,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2406 48),Z7137,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3335⟩,⟨⟨(R u68 Z1031 68),Z5476,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u98 Z1955 98),Z6368,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2674,Z7288,Z2674,Z2674⟩,Z3762⟩⟩,⟨⟨⟨Z320,Z4910,Z320,Z320⟩,⟨(R u89 Z1340 89),Z5751,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2172,Z6888,Z2172,Z2172⟩,⟨Z2988,Z7476,Z2988,Z2988⟩⟩,⟨⟨(R Z614 u75 75),Z5147,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1549 96),Z5951,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z7031,Z2311,Z2311⟩,⟨Z3152,Z7769,Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5306,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6244 u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2457 48),Z7157,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3452⟩,⟨⟨(R Z1142 u85 85),Z5502,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,Z6400,Z2004,Z2004⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7316 u75 75),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4756,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1195 u85 85),Z5579,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2041 48),Z6574,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2833,(R Z7373 u75 75),Z2833,Z2833⟩⟩,⟨⟨(R u68 Z385 68),Z5061,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1414 32),Z5815,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R Z6926 u75 75),Z2212,Z2212⟩,⟨Z3035,Z7537,Z3035,Z3035⟩⟩,⟨⟨Z669,Z5211,Z669,Z669⟩,⟨(R u96 Z1602 96),Z6110,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,(R Z7065 u75 75),Z2343,Z2343⟩,⟨Z3211,Z7807,Z3211,Z3211⟩⟩,⟨⟨(R u3 Z953 3),Z5395,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6297,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R u112 Z2485 112),Z7198,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3596⟩⟩,⟨⟨⟨Z247,Z4802,Z247,Z247⟩,⟨(R u96 Z1235 96),Z5658,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,⟨(R Z2890 u118 118),Z7403,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5091,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1456 96),Z5854,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z6957,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,Z7556,Z3075,Z3075⟩⟩,⟨⟨Z720,Z5244,Z720,Z720⟩,⟨(R u96 Z1648 96),Z6160,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z7091,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3262⟩,⟨⟨Z1017,Z5430,Z1017,Z1017⟩,⟨Z1917,Z6340,Z1917,Z1917⟩,⟨Z2648,Z7258,Z2648,Z2648⟩,Z3712⟩⟩,⟨⟨⟨Z293,Z4881,Z293,Z293⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5731,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2139,Z6689,Z2139,Z2139⟩,⟨Z2962,Z7454,Z2962,Z2962⟩⟩,⟨⟨(R u3 Z517 3),Z5132,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R Z1516 u85 85),Z5870,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2285 112),Z7009,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,Z7612,Z3121,Z3121⟩⟩,⟨⟨Z770,Z5280,Z770,Z770⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6210,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2410 48),Z7142,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3341⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5480,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u98 Z1968 98),Z6376,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2678 u115 115),(R Z7299 u75 75),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3829⟩⟩,⟨⟨⟨Z342,Z4932,Z342,Z342⟩,⟨Z1348,Z5776,Z1348,Z1348⟩,⟨(R u98 Z2179 98),Z6895,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2993,Z7486,Z2993,Z2993⟩⟩,⟨⟨Z628,Z5164,Z628,Z628⟩,⟨(R u96 Z1559 96),(R Z6040 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z7039,Z2315,Z2315⟩,⟨Z3156,Z7774,Z3156,Z3156⟩⟩,⟨⟨Z894,Z5312,Z894,Z894⟩,⟨(R Z1839 u34 34),(R Z6260 u75 75),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2466 48),Z7170,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3458⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5506,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2013,Z6416,Z2013,Z2013⟩,⟨Z2796,(R Z7323 u75 75),Z2796,Z2796⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4761,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1199,Z5583,Z1199,Z1199⟩,⟨(R u48 Z2048 48),Z6586,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2838 u115 115),(R Z7377 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z403,Z5065,Z403,Z403⟩,⟨(R u32 Z1425 32),Z5826,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2226,Z6933,Z2226,Z2226⟩,⟨(R Z3046 u115 115),Z7542,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z677,Z5218,Z677,Z677⟩,⟨(R u96 Z1606 96),Z6116,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,Z7069,Z2347,Z2347⟩,⟨Z3232,Z7821,Z3232,Z3232⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5411,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6314,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2515 113),Z7206,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩⟩,⟨⟨⟨Z267,Z4811,Z267,Z267⟩,⟨(R u96 Z1242 96),Z5679,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6630,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2924 113),Z7408,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z491,Z5096,Z491,Z491⟩,⟨(R u21 Z1474 21),Z5858,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2254 48),Z6965,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3087,Z7597,Z3087,Z3087⟩⟩,⟨⟨Z735,Z5257,Z735,Z735⟩,⟨(R u96 Z1652 96),Z6168,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z7098,(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1022,Z5455,Z1022,Z1022⟩,⟨(R Z1922 u97 97),Z6348,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7263,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3735⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4896,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1327,Z5742,Z1327,Z1327⟩,⟨(R Z2158 u34 34),Z6698,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7459,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u3 Z529 3),Z5139,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1523 32),Z5887,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z7016,Z2300,Z2300⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7617,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z774,Z5288,Z774,Z774⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z7146,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3397⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5491,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1980,Z6386,Z1980,Z1980⟩,⟨(R u113 Z2724 113),(R Z7304 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3858⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4957,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1369,Z5786,Z1369,Z1369⟩,⟨Z2189,(R Z6901 u75 75),Z2189,Z2189⟩,⟨Z2997,Z7493,Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5178,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),Z6048,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z7046,Z2327,Z2327⟩,⟨Z3165,Z7779,Z3165,Z3165⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5359,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u98 Z1845 98),(R Z6268 u75 75),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2473 112),(R Z7179 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3509⟩,⟨⟨(R u21 Z1152 21),Z5537,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2018,Z6424,Z2018,Z2018⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7328 u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4733,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1167,Z5558,Z1167,Z1167⟩,⟨Z2024,Z6437,Z2024,Z2024⟩,⟨Z2817,(R Z7363 u75 75),Z2817,Z2817⟩⟩,⟨⟨(R Z375 u4 4),Z5028,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u89 Z1388 89),Z5803,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2202,Z6910,Z2202,Z2202⟩,⟨Z3018,Z7499,Z3018,Z3018⟩⟩,⟨⟨Z652,Z5186,Z652,Z652⟩,⟨(R u32 Z1579 32),Z6080,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,(R Z7054 u75 75),Z2334,Z2334⟩,⟨Z3181,Z7785,Z3181,Z3181⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5372,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u68 Z1851 68),(R Z6282 u75 75),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2478 112),(R Z7187 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4766,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z5624,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z6596,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u54 Z2844 54),(R Z7384 u75 75),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u65 Z450 65),Z5070,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),Z5835,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2237 u75 75),Z6946,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3054,Z7548,Z3054,Z3054⟩⟩,⟨⟨Z694,Z5230,Z694,Z694⟩,⟨(R u32 Z1636 32),Z6138,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z7079,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3248,Z7851,Z3248,Z3248⟩⟩,⟨⟨Z993,Z5417,Z993,Z993⟩,⟨Z1900,Z6322,Z1900,Z1900⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7213,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3656⟩⟩,⟨⟨⟨Z276,Z4854,Z276,Z276⟩,⟨(R u89 Z1283 89),Z5707,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2122,Z6652,Z2122,Z2122⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7416,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z501,Z5101,Z501,Z501⟩,⟨(R u21 Z1486 21),Z5863,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2269 112),Z7001,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3101,Z7603,Z3101,Z3101⟩⟩,⟨⟨Z740,Z5262,Z740,Z740⟩,⟨(R u96 Z1657 96),Z6182,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z7104,(R u48 Z2403 48),(R u48 Z2403 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1028,Z5467,Z1028,Z1028⟩,⟨(R u54 Z1934 54),Z6365,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2671,Z7275,Z2671,Z2671⟩,Z3759⟩⟩,⟨⟨⟨Z309,Z4904,Z309,Z309⟩,⟨(R u89 Z1337 89),Z5748,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2168,Z6712,Z2168,Z2168⟩,⟨Z2984,Z7471,Z2984,Z2984⟩⟩,⟨⟨(R Z591 u4 4),Z5144,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1546 96),Z5942,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,Z7023,Z2307,Z2307⟩,⟨Z3145,Z7629,Z3145,Z3145⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5303,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6241 u75 75),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2435 112),Z7152,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3437⟩,⟨⟨(R u54 Z1114 54),Z5499,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1993,Z6392,Z1993,Z1993⟩,⟨(R u54 Z2754 54),(R Z7312 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4751,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1191,Z5564,Z1191,Z1191⟩,⟨(R u48 Z2032 48),Z6448,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2827,(R Z7369 u75 75),Z2827,Z2827⟩⟩,⟨⟨(R u68 Z380 68),Z5058,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u89 Z1401 89),Z5812,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2206,(R Z6919 u75 75),Z2206,Z2206⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7533,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z666,Z5197,Z666,Z666⟩,⟨(R u96 Z1599 96),Z6104,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z7061 u75 75),Z2340,Z2340⟩,⟨(R Z3206 u118 118),Z7795,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z936,Z5389,Z936,Z936⟩,⟨(R u98 Z1856 98),(R Z6292 u75 75),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2482 112),Z7194,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4780,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1221 32),Z5648,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z6604,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2876,(R Z7396 u75 75),Z2876,Z2876⟩⟩,⟨⟨Z472,Z5083,Z472,Z472⟩,⟨(R u96 Z1450 96),Z5849,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2241 u75 75),Z6953,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3061,Z7553,Z3061,Z3061⟩⟩,⟨⟨Z706,Z5236,Z706,Z706⟩,⟨(R u96 Z1645 96),Z6154,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z7087,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3258⟩,⟨⟨(R Z1014 u4 4),Z5427,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1907,Z6334,Z1907,Z1907⟩,⟨Z2645,Z7221,Z2645,Z2645⟩,Z3688⟩⟩,⟨⟨⟨Z283,Z4874,Z283,Z283⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5724,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R Z2134 u97 97),Z6668,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2946,Z7421,Z2946,Z2946⟩⟩,⟨⟨(R Z509 u66 66),Z5116,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u89 Z1504 89),Z5867,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),Z7006,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z7609,Z3108,Z3108⟩⟩,⟨⟨Z747,Z5266,Z747,Z747⟩,⟨(R u98 Z1752 98),Z6202,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u48 Z2407 48),Z7138,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3337⟩,⟨⟨Z1037,Z5477,Z1037,Z1037⟩,⟨(R u98 Z1957 98),Z6372,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2675 u115 115),(R Z7293 u75 75),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3763⟩⟩,⟨⟨⟨Z329,Z4915,Z329,Z329⟩,⟨(R u89 Z1341 89),Z5764,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u98 Z2176 98),Z6892,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2989,Z7477,Z2989,Z2989⟩⟩,⟨⟨Z618,Z5152,Z618,Z618⟩,⟨(R u96 Z1556 96),Z6029,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z7032,Z2312,Z2312⟩,⟨Z3153,Z7770,Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5308,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,(R Z6257 u75 75),Z1818,Z1818⟩,⟨(R u48 Z2458 48),Z7159,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3454⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5503,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2007,Z6413,Z2007,Z2007⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7317 u75 75),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4757,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1196 u85 85),Z5580,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2044 48),Z6576,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2834 u115 115),(R Z7374 u75 75),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u68 Z386 68),Z5062,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1419 32),Z5816,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R Z6929 u75 75),Z2217,Z2217⟩,⟨Z3037,Z7538,Z3037,Z3037⟩⟩,⟨⟨Z670,Z5212,Z670,Z670⟩,⟨(R u96 Z1603 96),Z6113,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,(R Z7066 u75 75),Z2344,Z2344⟩,⟨Z3222,Z7812,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5404,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u98 (R u68 Z1860 68) 98),Z6298,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨(R u112 Z2487 112),Z7199,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3614⟩⟩,⟨⟨⟨Z261,Z4804,Z261,Z261⟩,⟨(R u96 Z1236 96),Z5668,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,Z6620,Z2084,Z2084⟩,⟨Z2891,Z7404,Z2891,Z2891⟩⟩,⟨⟨Z486,Z5093,Z486,Z486⟩,⟨(R u96 Z1457 96),Z5855,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6958,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,Z7561,Z3077,Z3077⟩⟩,⟨⟨Z721,Z5247,Z721,Z721⟩,⟨(R u96 Z1649 96),Z6162,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z7092,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3264⟩,⟨⟨(R u68 Z1018 68),Z5436,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1918 u97 97),Z6342,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7259,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3719⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4887,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5733,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2140,Z6690,Z2140,Z2140⟩,⟨Z2965,Z7455,Z2965,Z2965⟩⟩,⟨⟨Z518,Z5133,Z518,Z518⟩,⟨(R u32 Z1520 32),Z5871,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z7012,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7614,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z771 u75 75),Z5281,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6212,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u48 Z2411 48),Z7143,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3393⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5484,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1974 u118 118),Z6377,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2679 u115 115),(R Z7300 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3830⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4933,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1349,Z5778,Z1349,Z1349⟩,⟨(R u98 Z2180 98),Z6897,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2994,Z7487,Z2994,Z2994⟩⟩,⟨⟨Z634,Z5167,Z634,Z634⟩,⟨(R u96 Z1560 96),Z6042,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2318,Z7040,Z2318,Z2318⟩,⟨Z3157,Z7775,Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5323,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1840 u4 4) u34 34),(R Z6262 u75 75),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u48 Z2467 48),(R Z7173 u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3460⟩,⟨⟨(R Z1147 u118 118),Z5507,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2014,Z6418,Z2014,Z2014⟩,⟨Z2797,(R Z7324 u75 75),Z2797,Z2797⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4762,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1200 u85 85),Z5585,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2050 48),Z6588,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2839 u115 115),(R Z7379 u75 75),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u65 Z437 65),Z5066,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1426 32),Z5827,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2227,Z6940,Z2227,Z2227⟩,⟨(R Z3047 u115 115),Z7543,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z678,Z5220,Z678,Z678⟩,⟨(R u96 Z1607 96),Z6118,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z7073,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3233,Z7827,Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5413,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6316,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7207,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3618⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4812,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),Z5692,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6632,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2927 113),Z7409,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,Z5097,Z492,Z492⟩,⟨Z1476,Z5859,Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6967,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3092,Z7598,Z3092,Z3092⟩⟩,⟨⟨Z736,Z5258,Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z6170 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z7099,(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u68 Z1023 68),Z5459,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1923 u97 97),Z6349,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2666,Z7264,Z2666,Z2666⟩,Z3738⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4897,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1329 u25 25),Z5743,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2159,Z6700,Z2159,Z2159⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7460,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z531,Z5140,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5895,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2302,Z7018,Z2302,Z2302⟩,⟨Z3133,Z7619,Z3133,Z3133⟩⟩,⟨⟨(R Z775 u75 75),Z5290,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1770,(R Z6234 u75 75),Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z7148,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3399⟩,⟨⟨(R u21 Z1101 21),Z5494,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1988,Z6388,Z1988,Z1988⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7305 u75 75),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3859⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4959,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1378,Z5787,Z1378,Z1378⟩,⟨Z2192,Z6903,Z2192,Z2192⟩,⟨Z2998,Z7494,Z2998,Z2998⟩⟩,⟨⟨Z645,Z5180,Z645,Z645⟩,⟨(R u32 Z1575 32),Z6052,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z7047,Z2328,Z2328⟩,⟨(R u54 Z3166 54),Z7780,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z920,Z5360,Z920,Z920⟩,⟨(R u98 Z1846 98),(R Z6270 u75 75),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2474 112),(R Z7180 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3510⟩,⟨⟨(R u21 Z1160 21),Z5538,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2019,Z6426,Z2019,Z2019⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7329 u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4736,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1173,Z5561,Z1173,Z1173⟩,⟨Z2025,Z6440,Z2025,Z2025⟩,⟨Z2821,(R Z7364 u75 75),Z2821,Z2821⟩⟩,⟨⟨Z377,Z5053,Z377,Z377⟩,⟨(R u89 Z1390 89),Z5807,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2203,Z6913,Z2203,Z2203⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7500,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z657,Z5189,Z657,Z657⟩,⟨(R u32 Z1580 32),Z6088,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,(R Z7055 u75 75),Z2335,Z2335⟩,⟨Z3190,Z7786,Z3190,Z3190⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5374,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1852,(R Z6284 u75 75),Z1852,Z1852⟩,⟨(R u112 Z2479 112),Z7188,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1215 32),Z5628,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6598,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u54 Z2852 54),(R Z7392 u75 75),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5071,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1444 96),Z5836,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2238 u75 75),Z6950,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3055,Z7549,Z3055,Z3055⟩⟩,⟨⟨Z695,Z5231,Z695,Z695⟩,⟨(R u32 Z1642 32),Z6140,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z7080,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3250⟩,⟨⟨Z1002,Z5420,Z1002,Z1002⟩,⟨Z1901,Z6324,Z1901,Z1901⟩,⟨(R u113 Z2557 113),Z7218,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3658⟩⟩,⟨⟨⟨Z277,Z4857,Z277,Z277⟩,⟨(R u89 Z1284 89),Z5712,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2130 u97 97),Z6658,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2936 113),Z7417,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z504,Z5103,Z504,Z504⟩,⟨(R Z1489 u25 25),Z5864,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2273 112),Z7002,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3103,Z7604,Z3103,Z3103⟩⟩,⟨⟨Z741,Z5263,Z741,Z741⟩,⟨(R u96 Z1658 96),Z6184,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z7105,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3331⟩,⟨⟨(R u68 Z1029 68),Z5473,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u54 Z1940 54),Z6366,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2672,Z7279,Z2672,Z2672⟩,Z3760⟩⟩,⟨⟨⟨Z310,Z4906,Z310,Z310⟩,⟨(R u89 Z1338 89),Z5749,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u98 Z2170 98),(R Z6885 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2985,Z7472,Z2985,Z2985⟩⟩,⟨⟨(R u68 Z605 68),Z5145,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1547 96),Z5946,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z7025,Z2308,Z2308⟩,⟨Z3146,Z7630,Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5304,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6242 u75 75),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2436 112),Z7154,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3439⟩,⟨⟨Z1133,Z5500,Z1133,Z1133⟩,⟨Z1996,Z6396,Z1996,Z1996⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7313 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4753,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1192,Z5565,Z1192,Z1192⟩,⟨(R u48 Z2038 48),Z6570,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2828,(R Z7370 u75 75),Z2828,Z2828⟩⟩,⟨⟨Z382,Z5059,Z382,Z382⟩,⟨Z1404,Z5813,Z1404,Z1404⟩,⟨Z2208,(R Z6923 u75 75),Z2208,Z2208⟩,⟨Z3031,Z7535,Z3031,Z3031⟩⟩,⟨⟨Z667,Z5203,Z667,Z667⟩,⟨(R u96 Z1600 96),(R Z6106 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,(R Z7062 u75 75),Z2341,Z2341⟩,⟨(R Z3208 u118 118),Z7796,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z941,Z5393,Z941,Z941⟩,⟨(R u98 (R u68 Z1857 68) 98),Z6294,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R u112 Z2483 112),Z7195,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4782,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1229 96),Z5649,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z6606,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2887 u118 118),Z7398,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z475,Z5088,Z475,Z475⟩,⟨(R u96 Z1451 96),Z5852,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,⟨Z3066,Z7554,Z3066,Z3066⟩⟩,⟨⟨Z718,Z5242,Z718,Z718⟩,⟨(R u96 Z1646 96),Z6156,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z7088,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3260⟩,⟨⟨(R Z1015 u4 4),Z5428,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1911,Z6336,Z1911,Z1911⟩,⟨Z2646,Z7223,Z2646,Z2646⟩,Z3708⟩⟩,⟨⟨⟨Z288,Z4875,Z288,Z288⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5727,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2135 u97 97),Z6670,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2958,Z7422,Z2958,Z2958⟩⟩,⟨⟨(R Z510 u66 66),Z5122,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u89 Z1505 89),Z5868,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),Z7007,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,Z7610,Z3109,Z3109⟩⟩,⟨⟨Z748,Z5267,Z748,Z748⟩,⟨(R u98 Z1755 98),Z6205,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u48 Z2408 48),Z7139,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3339⟩,⟨⟨(R u21 Z1044 21),Z5478,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1959,Z6373,Z1959,Z1959⟩,⟨(R Z2676 u115 115),(R Z7294 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3764⟩⟩,⟨⟨⟨Z330,Z4916,Z330,Z330⟩,⟨(R u89 Z1342 89),Z5765,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u98 Z2177 98),Z6893,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2990,Z7483,Z2990,Z2990⟩⟩,⟨⟨Z621,Z5159,Z621,Z621⟩,⟨(R u96 Z1557 96),Z6032,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z7037 u75 75),Z2313,Z2313⟩,⟨Z3154,Z7772,Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5309,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1824,(R Z6258 u75 75),Z1824,Z1824⟩,⟨(R u48 Z2460 48),Z7160,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3455⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5504,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2009,Z6414,Z2009,Z2009⟩,⟨Z2787,(R Z7318 u75 75),Z2787,Z2787⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4759,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1197 u85 85),Z5581,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2045 48),Z6578,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2835 u115 115),(R Z7375 u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u68 Z392 68),Z5063,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1420 32),Z5819,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R Z6930 u75 75),Z2218,Z2218⟩,⟨Z3041,Z7539,Z3041,Z3041⟩⟩,⟨⟨Z671,Z5213,Z671,Z671⟩,⟨(R u96 Z1604 96),Z6114,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,(R Z7067 u75 75),Z2345,Z2345⟩,⟨Z3228,Z7816,Z3228,Z3228⟩⟩,⟨⟨Z967,Z5405,Z967,Z967⟩,⟨Z1871,Z6300,Z1871,Z1871⟩,⟨(R u113 Z2507 113),Z7200,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨Z262,Z4807,Z262,Z262⟩,⟨(R u96 Z1238 96),Z5669,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6624,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2892 u118 118),Z7405,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z488,Z5094,Z488,Z488⟩,⟨(R u96 Z1458 96),Z5856,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6962,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,Z7562,Z3078,Z3078⟩⟩,⟨⟨Z723,Z5253,Z723,Z723⟩,⟨(R u96 Z1650 96),Z6164,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z7093,(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1019,Z5439,Z1019,Z1019⟩,⟨(R Z1919 u97 97),Z6344,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7261,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3724⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4889,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1307,Z5738,Z1307,Z1307⟩,⟨Z2142,Z6692,Z2142,Z2142⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7457,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z519,Z5137,Z519,Z519⟩,⟨(R u32 Z1521 32),Z5872,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7014,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7615,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z772 u75 75),Z5284,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6218,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u112 Z2428 112),Z7144,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3394⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5486,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1977,Z6378,Z1977,Z1977⟩,⟨(R u113 Z2718 113),(R Z7301 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3831⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4935,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1359,Z5784,Z1359,Z1359⟩,⟨(R u98 Z2182 98),Z6898,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2995,Z7488,Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5173,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1561 96),Z6045,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z7044,Z2319,Z2319⟩,⟨Z3158,Z7776,Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5325,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1843 u4 4),(R Z6264 u75 75),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2471 48),(R Z7174 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3462⟩,⟨⟨Z1148,Z5508,Z1148,Z1148⟩,⟨Z2015,Z6420,Z2015,Z2015⟩,⟨Z2807,(R Z7325 u75 75),Z2807,Z2807⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4763,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1206 32),Z5586,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z6590,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,(R Z7380 u75 75),Z2840,Z2840⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5067,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1430 32),Z5831,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,Z6942,Z2229,Z2229⟩,⟨(R Z3049 u115 115),Z7544,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z679,Z5221,Z679,Z679⟩,⟨(R u32 Z1628 32),Z6120,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),Z7075,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,Z7828,Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5414,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6318,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2550 113),Z7208,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4848,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),Z5702,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z6640,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7410,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z495,Z5098,Z495,Z495⟩,⟨(R u21 Z1480 21),Z5860,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),Z6968,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3093,Z7599,Z3093,Z3093⟩⟩,⟨⟨Z737,Z5259,Z737,Z737⟩,⟨(R u96 Z1654 96),(R Z6172 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z7100,(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1024,Z5460,Z1024,Z1024⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨Z2667,Z7266,Z2667,Z2667⟩,Z3739⟩⟩,⟨⟨⟨Z300,Z4900,Z300,Z300⟩,⟨Z1333,Z5744,Z1333,Z1333⟩,⟨(R Z2162 u34 34),Z6704,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2978,Z7465,Z2978,Z2978⟩⟩,⟨⟨Z581,Z5141,Z581,Z581⟩,⟨(R u32 Z1532 32),Z5922,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2304,Z7019,Z2304,Z2304⟩,⟨Z3139,Z7620,Z3139,Z3139⟩⟩,⟨⟨Z777,Z5291,Z777,Z777⟩,⟨(R u3 Z1783 3),(R Z6236 u75 75),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2432 112),Z7149,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3433⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5495,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1989,Z6389,Z1989,Z1989⟩,⟨(R u54 Z2748 54),(R Z7306 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3860⟩⟩,⟨⟨⟨Z353,Z4962,Z353,Z353⟩,⟨Z1380,Z5788,Z1380,Z1380⟩,⟨Z2193,Z6904,Z2193,Z2193⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨Z646,Z5183,Z646,Z646⟩,⟨(R u32 Z1576 32),Z6066,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z7049,Z2329,Z2329⟩,⟨(R u54 Z3167 54),Z7781,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z922,Z5362,Z922,Z922⟩,⟨(R u98 Z1847 98),(R Z6272 u75 75),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2475 112),(R Z7181 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3512⟩,⟨⟨(R u21 Z1161 21),Z5540,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2020,Z6428,Z2020,Z2020⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7330 u75 75),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31970 ok31970)
