import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326245) (lf 1125984579304505366) (lf 90117)) (node (lf 1026919682631073957) (lf 7896107267041817853976) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276964864197) (lf 88521021857818) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14966972575) (lf 137448080441352) (lf 14966972575) (lf 14966972575))) (node (node (lf 112709673787525) (lf 3473755) (lf 108861986488346) (lf 112709673787525)) (node (lf 12684992677) (lf 7379535384781250838556) (lf 12684992677) (lf 12684992677)) (node (lf 51132458688581) (lf 141303754113038) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150666052579048063176) (lf 7231799293808627335180) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10182981059645284720644) (lf 7379400270195359711248) (lf 1107996570148225062) (lf 10182981059645284720644)) (node (lf 12617973941) (lf 7896134291938117009438) (lf 12617973941) (lf 12617973941)) (node (lf 5436448841) (lf 1157554856941944858) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672231) (lf 7231799294908138962958) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 981871590655615122) (lf 6346436649659320827928) (lf 16779149420) (lf 981871590655615122)) (node (lf 12685058221) (lf 9297978767246163886132) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 135253219090502) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 1044917583901540372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 1107993270539550742) (lf 11074084997)) (node (lf 126456052433063) (lf 9372026936926361485336) (lf 126456052433063) (lf 126456052433063)) (node (lf 126457663258823) (lf 1062938031873163272) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810641) (lf 90169080578056) (lf 1810641) (lf 1810641))) (node (node (lf 25840603766799) (lf 3342701) (lf 1108016360552513562) (lf 25840603766799)) (node (lf 11879702671) (lf 8043744272225569259548) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849485) (lf 127550328414228) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823917) (lf 8560027917512914272268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782161559) (lf 6715398548333900709904) (lf 1107996572161491012) (lf 118209782161559)) (node (lf 855785096552431766) (lf 9371729708147047514152) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698602709) (lf 1044925280483049505) (lf 14698602709) (lf 14698602709)) (node (lf 13872528070709319761976) (lf 1107970180258152462) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 846764701413228684) (lf 6641602569237720039448) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523341855) (lf 9298140896832749518900) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 1157554862176436328) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260681) (lf 909817289648668692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205152083120300036) (lf 3178821) (lf 8781713111068560949270) (lf 9740205152083120300036)) (node (lf 128104447402149) (lf 9297870667660967264284) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 1157516373094875148) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 111059801817096) (lf 15369543845) (lf 15369543845))) (node (node (lf 113261375783055) (lf 3424633) (lf 1107993271479074852) (lf 113261375783055)) (node (lf 3288702993) (lf 6715398556030482104350) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 1157509776696098838) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 8707754992490189996044) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84628054252200188107194376) (lf 9371846788543219826704) (lf 8781695123058330501190) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 7600959370658021179432) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 1157552658723962918) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025498287898684) (lf 8781532962685419290638) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 86441664369572614550798350) (lf 9297942723055982067736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056829) (lf 9372026953419035902006) (lf 1056829) (lf 1056829)) (node (lf 8389369941) (lf 141304023335022) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 1071964470836232212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1812062219) (lf 3260747) (lf 1107975678621679642) (lf 1812062219)) (node (lf 12483674284) (lf 8043564128240474112028) (lf 12483674284) (lf 12483674284)) (node (lf 1663051) (lf 675618018088370190) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 8559928838321111941132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697059465) (lf 3441023) (lf 1108016361223602212) (lf 114908697059465)) (node (lf 3959873589) (lf 9371765731446508404766) (lf 3959873589) (lf 3959873589)) (node (lf 113813078204559) (lf 10805755926) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 16778362892) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 6198817661073102192664) (lf 130855440597066) (lf 50031738740763)) (node (lf 1126004373065261210) (lf 9372026947921477763116) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577650839) (lf 1062957275004371012) (lf 16577650839) (lf 16577650839)) (node (lf 9445881521099733975230) (lf 127552879132686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319071) (lf 7822239225953552613400) (lf 1319071) (lf 1319071)) (node (lf 2105521) (lf 9372026963314640552008) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 7305550239107557474312) (lf 6376087639) (lf 6376087639)) (node (lf 3293467) (lf 15570108436) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 8707601875600417259542) (lf 1089541)) (node (lf 1368103) (lf 9371864807339775852568) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 725157614459142152) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 778321) (lf 8707538817509052563464) (lf 778321) (lf 778321))) (node (node (lf 95118293049477) (lf 3440993) (lf 1107996569342918682) (lf 95118293049477)) (node (lf 15906349229) (lf 7896044218846057807900) (lf 15906349229) (lf 15906349229)) (node (lf 59928820162629) (lf 141297310679060) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 82472767504396) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 47830836387863) (lf 6715326490739862650896) (lf 1108013062822887462) (lf 47830836387863)) (node (lf 1499191) (lf 9371873817837565493278) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 10335821850) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 8781325797102559870990) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 6862945483724127797272) (lf 137455464202350) (lf 1286173)) (node (lf 16980091053) (lf 7822338320538517733428) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 1044946175029739594) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 135249996726292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 8781541974282720559126) (lf 13221798021)) (node (lf 22542605918217) (lf 6420178592157042720796) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 17248092168) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 91268592222216) (lf 2105561) (lf 2105561))) (node (node (lf 43432789794827) (lf 3309935) (lf 7231871364596804927524) (lf 43432789794827)) (node (lf 12819226791) (lf 9371927859933582409756) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 129753177489428) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 7231871351402665394188) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963857191877664914) (lf 7379508356586416799760) (lf 129755526299716) (lf 963857191877664914)) (node (lf 9076653869361651826838) (lf 7822230227550390878248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14631485652) (lf 1071946882073083940) (lf 14631485652) (lf 14631485652)) (node (lf 1153058410315055288) (lf 7305649321597894688782) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990895282853224588) (lf 7895981166252251250712) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 7896107283534492270646) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356811) (lf 135255500791912) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211535) (lf 11006148628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 1108016360284078102) (lf 110510650499205)) (node (lf 128105521160359) (lf 6862945485923151052828) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 1044923633632083980) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1108013060809621512) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3539321) (lf 108862657576996) (lf 9346855575561)) (node (lf 7583703057) (lf 8043564129339985739806) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330831) (lf 1157515274254319638) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 1126008767889588236) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972878685320454294) (lf 9372026932528314974224) (lf 129755660517446) (lf 972878685320454294)) (node (lf 12416622745) (lf 8855364989270316662824) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 1157555957258895398) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609606910140) (lf 7453376396575170412558) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 105014031999119) (lf 7527082313574408159256) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564857) (lf 8043699252721969889338) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 2105594) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 909835981346619412) (lf 3277079) (lf 3277079)))) (node (node (node (lf 42334217674763) (lf 3457357) (lf 8560036932408750424090) (lf 42334217674763)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 12175256455500821782538) (lf 1157516373229092878) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1621357445551554600) (lf 675616911396077580) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674638256168252833928) (lf 5756068777307456864272) (lf 137455463596068) (lf 7674638256168252833928)) (node (lf 168229171806260) (lf 7822257243650597011486) (lf 168229171806260) (lf 168229171806260)) (node (lf 131406606491847) (lf 141303754178582) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856913457) (lf 738668406630416398) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404369013426366930954) (lf 6715326495137909162008) (lf 137455463907402) (lf 10404369013426366930954)) (node (lf 4094124061) (lf 7822239238048180518958) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 13154656324) (lf 1777753) (lf 1777753)) (node (lf 1056895) (lf 129751902421006) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 9372081008709192351820) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 78074452492296) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 15972810772) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 4630585349) (lf 3457321) (lf 7231871356900223533078) (lf 4630585349)) (node (lf 161631833489447) (lf 8855364980474223640600) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 725164211529007112) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056849) (lf 7305604282303086018568) (lf 1056849) (lf 1056849))) (node (node (lf 918820095555379332) (lf 3539297) (lf 127553684439066) (lf 918820095555379332)) (node (lf 130303739076749) (lf 9297996768450533867548) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 141298250317844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 7305604284502109274124) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047977422454807) (lf 7895918111459421437968) (lf 16510140454) (lf 1252047977422454807)) (node (lf 3691307031) (lf 9150566932148176764958) (lf 3691307031) (lf 3691307031)) (node (lf 16174948559) (lf 137449759260698) (lf 16174948559) (lf 16174948559)) (node (lf 135805189939383) (lf 6051225688587089690638) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 33537051025421) (lf 7822176175558769311768) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 17248632906) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 891797393312530452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541129293829) (lf 3350935) (lf 8707773012386257649686) (lf 22541129293829)) (node (lf 57727649128485) (lf 7379409283991684235292) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 141296639574028) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445732885817342951584) (lf 8781532959386884407304) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 9961593097067841052682) (lf 3441009) (lf 91270471270436) (lf 9961593097067841052682)) (node (lf 16040583343) (lf 6862945487022662680606) (lf 16040583343) (lf 16040583343)) (node (lf 8707800064226900869260) (lf 141303216979988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399366860) (lf 7453367388276404027404) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1253401) (lf 7896026197850478526480) (lf 1126030761880567876) (lf 1253401)) (node (lf 3825655849) (lf 7527091329569755938856) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 17248321572) (lf 1744981) (lf 1744981)) (node (lf 140204578660539) (lf 1107975677816373262) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915351) (lf 7379481339386699038744) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 8855355989767643299894) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 15839010924) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408145) (lf 909818389160312852) (lf 3408145) (lf 3408145)))) (node (node (node (lf 756688309946753156) (lf 3293511) (lf 137455463481366) (lf 756688309946753156)) (node (lf 6789194545579406164104) (lf 6641602571436743295004) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 10805673996) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1108016359344553992) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3391869) (lf 8781559996377811468324) (lf 26939175837705)) (node (lf 16174686383) (lf 7527082316872943042590) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 909815645481811990) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452463) (lf 1107996568403394572) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17044376608779) (lf 6420169582758764707864) (lf 16510402630) (lf 17044376608779)) (node (lf 16711622809) (lf 9372026945722454507560) (lf 16711622809) (lf 16711622809)) (node (lf 14564384919) (lf 17248337958) (lf 14564384919) (lf 14564384919)) (node (lf 2089087) (lf 8560199055398266290190) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 8043591147639215128600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548473) (lf 8855419042361449857082) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 630578715964833800) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 13288128532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217707533) (lf 3391829) (lf 8560172040397571784730) (lf 42334217707533)) (node (lf 59927477723173) (lf 9297969746852769595420) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410416455883) (lf 909805198712061966) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 882782497342128140) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944596496389) (lf 6715299469142098378768) (lf 107763280150566) (lf 15944596496389)) (node (lf 4094074917) (lf 9150422816960100646942) (lf 4094074917) (lf 4094074917)) (node (lf 8191291231262545068174) (lf 1157515274522755098) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 909805195020632078) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 102814874558611) (lf 7600770210677578252312) (lf 1108016365787005032) (lf 102814874558611)) (node (lf 8389107765) (lf 9150485876150976970798) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 137452108128324) (lf 5973401625) (lf 5973401625)) (node (lf 2105599) (lf 1108016359747207182) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681447600132) (lf 7600896311467144855576) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1459212463857246212) (lf 9372026971011221946454) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070935) (lf 747672307484491784) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 16779231252) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2483200005) (lf 3457325) (lf 91269531746326) (lf 2483200005)) (node (lf 100067236446375) (lf 7896161310237346398232) (lf 100067236446375) (lf 100067236446375)) (node (lf 127008023060679) (lf 891801246032773128) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827025) (lf 7231862342004387381256) (lf 1827025) (lf 1827025))) (node (node (lf 1171471) (lf 3342697) (lf 129752707727386) (lf 1171471)) (node (lf 61027123585063) (lf 8855355975473992138780) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793849541) (lf 107762944606228) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868396) (lf 1107970180123934732) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100615582834835) (lf 6715371526736136437776) (lf 1107994373138202692) (lf 100615582834835)) (node (lf 135802102669479) (lf 7379481348182792060968) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432081) (lf 882795697723179044) (lf 14027432081) (lf 14027432081)) (node (lf 1117028512710705334) (lf 8559982882616152113166) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85837127663781805736280084) (lf 9150341748868272947224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 8043735278220454035508) (lf 4228309023) (lf 4228309023)) (node (lf 1558297154291458074) (lf 141303754604618) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3547567) (lf 135250265194516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 8781695096670051434518) (lf 40133852274697)) (node (lf 89464347826477860678565896) (lf 7895918118056491204636) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 1157509776025010188) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 8707754990291166740488) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198713999) (lf 3539313) (lf 7453367401470543560740) (lf 113811198713999)) (node (lf 131403384938639) (lf 8043537107742221467678) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 2105364) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 1107993269868462092) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 48929945346057) (lf 7822320286348798918672) (lf 8560199086184591867974) (lf 48929945346057)) (node (lf 3825541145) (lf 9150404808059149271080) (lf 3825541145) (lf 3825541145)) (node (lf 1531274456747122708) (lf 1157533967026012198) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 138555311210682) (lf 1107976777328017422) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 34636696838159) (lf 7895990173451506008088) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 9371873831031705026614) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 17248927854) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 891820483057057812) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900812294652559497) (lf 3490121) (lf 7453223280784909303834) (lf 900812294652559497)) (node (lf 8560118009301034123400) (lf 9297933718055750565916) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 141304022532108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 639588114242846732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82209907429036952849055752) (lf 3506557) (lf 1108013062688669732) (lf 82209907429036952849055752)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 1062938032812687382) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788341934) (lf 1126027459587538956) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 50029725442059) (lf 7379400274593406222360) (lf 127556905664586) (lf 50029725442059)) (node (lf 16845873339) (lf 9297969755648862617644) (lf 16845873339) (lf 16845873339)) (node (lf 16577716439) (lf 141304022745126) (lf 16577716439) (lf 16577716439)) (node (lf 14093889002892771967038) (lf 1107996568537612302) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 270367) (lf 6863008534118911098904) (lf 270367) (lf 270367)) (node (lf 1515697) (lf 9372026955618059157562) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 639585915219591176) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 1071967769371164692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 81000834017446539126980612) (lf 3539285) (lf 1126007669317468186) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 7896026204447548293148) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14631403723) (lf 1157555955648282638) (lf 14631403723) (lf 14631403723)) (node (lf 136905372803273) (lf 1062926485121302540) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801155093) (lf 7895891089861657165840) (lf 1107994371124936742) (lf 46732801155093)) (node (lf 33538661720085) (lf 7896107270340352737310) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 891801247240732698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014896) (lf 9529622542) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120407194820755) (lf 8855148807692109463576) (lf 130857722298476) (lf 120407194820755)) (node (lf 12685107381) (lf 9372062977818008420398) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1071965573770756166) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 738672804676943892) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 9297996766251510611992) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 88519813898248) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038159) (lf 1044909887320129544) (lf 14967038159) (lf 14967038159)) (node (lf 3195173) (lf 7305604289999667413014) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 17314168836) (lf 3162407) (lf 7231862349700968775702) (lf 17314168836)) (node (lf 1026915284316102788) (lf 9150485864056349065240) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 954875284611965060) (lf 1319041) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587295) (lf 7231799291609604079624) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3318163) (lf 1107994370319630362) (lf 95118293082253)) (node (lf 11611185293) (lf 7527109337371195686940) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710789) (lf 137449759162382) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 7453160222693544607756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10182981059645553156100) (lf 8043483056850111528976) (lf 8707908129171172032550) (lf 10182981059645553156100)) (node (lf 12349513892) (lf 8043708244528061857822) (lf 12349513892) (lf 12349513892)) (node (lf 7583965261) (lf 1071945232335880218) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 7305586271203111387150) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952629915) (lf 6420223625954293252120) (lf 137455464185964) (lf 981886983952629915)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 141303754571846) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 1062931982679457812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 1126007669049032726) (lf 13221568645)) (node (lf 1384489) (lf 9372062965723380514840) (lf 1384489) (lf 1384489)) (node (lf 126458200129735) (lf 1157554855733985288) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105565) (lf 1107975677413720072) (lf 2105565) (lf 2105565))) (node (node (lf 43432789811215) (lf 3211631) (lf 16510042138) (lf 43432789811215)) (node (lf 16040468655) (lf 8855419025868775440412) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871693) (lf 127554154201108) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 90169349013516) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488019) (lf 7379481334988652527632) (lf 8781695121958818873412) (lf 100615985488019)) (node (lf 1107989974287311014) (lf 6715425583125804515368) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430150803) (lf 1044925284308811812) (lf 14430150803) (lf 14430150803)) (node (lf 13872528070709319761976) (lf 1125984578767634446) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 990879889489084556) (lf 7379472332187444281368) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325111) (lf 9298239976024551850036) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 1071984265468428392) (lf 14967070923) (lf 14967070923)) (node (lf 3293449) (lf 1044925280483049492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205152083657170948) (lf 3195205) (lf 129752439291926) (lf 9740205152083657170948)) (node (lf 97318121824393) (lf 9371657643955939688476) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 882794047046451212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070777794724) (lf 1107996568134959112) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 927837191354318991) (lf 3449251) (lf 1126007669988556836) (lf 927837191354318991)) (node (lf 7583703085) (lf 6862972508620426952734) (lf 7583703085) (lf 7583703085)) (node (lf 52232104534031) (lf 738672804677034006) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648386740367253582) (lf 8781541968785162420236) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 119307280507017) (lf 9371864802941729341456) (lf 127556637229126) (lf 119307280507017)) (node (lf 12416639129) (lf 7896107275837910876200) (lf 12416639129) (lf 12416639129)) (node (lf 120960776315076) (lf 1062940782329954342) (lf 120960776315076) (lf 120960776315076)) (node (lf 14020102025498287898684) (lf 107761669537806) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 86441664369572614550765582) (lf 9371729699350954491928) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 9372062982216054931510) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 2015393) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 13153894420) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5033287691) (lf 3293515) (lf 1125990077131161626) (lf 5033287691)) (node (lf 1425580) (lf 6715425576528734748700) (lf 1425580) (lf 1425580)) (node (lf 50033081294923) (lf 725164211931660302) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 78074720927756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697043081) (lf 3473791) (lf 1126030759733084196) (lf 114908697043081)) (node (lf 450613) (lf 7379535385880762466334) (lf 450613) (lf 450613)) (node (lf 131406606491851) (lf 10067386390) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 137455463399436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738707979) (lf 6346391613663047041048) (lf 1108016363773739082) (lf 50031738707979)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 1157554859760517188) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099197104318) (lf 1108013061212274702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319069) (lf 7896026202248525037592) (lf 1319069) (lf 1319069)) (node (lf 2105505) (lf 9371927886321861476428) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 7453124191697502322696) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 135255500324884) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 90170020102166) (lf 872488965)) (node (lf 30239724216359) (lf 7822347312344609701912) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 88519813005320) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 82472499068936) (lf 761937) (lf 761937))) (node (node (lf 112711552835717) (lf 3473761) (lf 1126010967852400666) (lf 112711552835717)) (node (lf 15906218125) (lf 8043618171436002656284) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 88521021014036) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 1107967981100646412) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 47832447000599) (lf 6862900443329807499280) (lf 129753513033766) (lf 47832447000599)) (node (lf 3825655831) (lf 8043735266125826129950) (lf 3825655831) (lf 3825655831)) (node (lf 7583965201) (lf 17248239642) (lf 7583965201) (lf 7583965201)) (node (lf 140204310323415) (lf 82472901722126) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15944730714125) (lf 7379454317788934766616) (lf 2048246) (lf 15944730714125)) (node (lf 16980091037) (lf 8043699249423435006004) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1071967772794011722) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 738675003700232212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882795696314450053) (lf 3424565) (lf 108861718052886) (lf 882795696314450053)) (node (lf 57727112241189) (lf 6641539521041959993372) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 137449759113224) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 1107976776925364232) (lf 1777825) (lf 1777825))) (node (node (lf 43433863536651) (lf 3342703) (lf 7305658340891777351716) (lf 43433863536651)) (node (lf 11745419407) (lf 9372026939125384740892) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629901) (lf 129751030005780) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 91268860657676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386017198226) (lf 7527082309176361648144) (lf 1108015263859441732) (lf 963870386017198226)) (node (lf 1107989974220062870) (lf 8855247895680004816936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14363033746) (lf 11006148641) (lf 14363033746) (lf 14363033746)) (node (lf 9445854497302006923448) (lf 7453223274187839537166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1302559) (lf 6641611576436974796824) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 8855337975369133785142) (lf 12819292335) (lf 12819292335)) (node (lf 16846119115) (lf 141303754850408) (lf 16846119115) (lf 16846119115)) (node (lf 3244303) (lf 135250936365076) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261111941) (lf 3162439) (lf 1126030758793560086) (lf 110512261111941)) (node (lf 128104447402121) (lf 7379454319987958022172) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 1062938032141598732) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 129751499767816) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3187075) (lf 1107994370990719012) (lf 26939175854093)) (node (lf 11879702701) (lf 8855220868584682405918) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 747686058896179222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735727) (lf 8560199054298754662412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7969822190145161576584) (lf 5829873772398985314328) (lf 1108015263993659462) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 9150512894450206359592) (lf 16711622837) (lf 16711622837)) (node (lf 1540282755513507862) (lf 11140382753) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1153060609606779068) (lf 8560181040999756775438) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122606218043535) (lf 7600869289869380583448) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 9371864826031473524794) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 16779231393) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 1044943972181000212) (lf 3293463) (lf 3293463)))) (node (node (node (lf 15944059559941) (lf 3490125) (lf 91269800181786) (lf 15944059559941)) (node (lf 26941055082509) (lf 7600869292068403839004) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486230763086635018) (lf 882794047180668942) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1621361843598065704) (lf 693631310173995020) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10403111059) (lf 5829855753602429288464) (lf 7453367402570055188518) (lf 10403111059)) (node (lf 1482805) (lf 7896044219945569435678) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 137449759227926) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991999184944) (lf 747675606019375118) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10404369013426501148682) (lf 6862900447727854010392) (lf 129757942218856) (lf 10404369013426501148682)) (node (lf 8389107771) (lf 8043618181331607306286) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 13154394180) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 1108015260235563022) (lf 1056893) (lf 1056893))) (node (node (lf 29140078370853) (lf 9297978751853001097240) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336097181701) (lf 8855419053356566134862) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523604047) (lf 1107963582785634312) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 135255903027220) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1409392645) (lf 3522857) (lf 7453232285785140805654) (lf 1409392645)) (node (lf 161631833538599) (lf 9150512885654113337368) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 738678858701897736) (lf 179226167328839) (lf 179226167328839)) (node (lf 106390194915959185433296928) (lf 8559982879317617229832) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828891648401540) (lf 3178857) (lf 1108013062017581082) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 9371783744745506291740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 91270269943828) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 8559982881516640485388) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033067543) (lf 8043492064049366286352) (lf 16778575910) (lf 1252047979033067543)) (node (lf 34638307581975) (lf 9298140884738121613342) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027448465) (lf 141304022646810) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371723990) (lf 7231817309306648477710) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 51129237069837) (lf 7895963151853741735960) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 7822347327737772490804) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 135253486813217) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 909811792090447892) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133315338245) (lf 3375425) (lf 8781559988681230073878) (lf 40133315338245)) (node (lf 57728185999397) (lf 7526983236581629083676) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 725162012774154252) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581))) (node (node (lf 9961593105863934074890) (lf 3457393) (lf 1107976778804412452) (lf 9961593105863934074890)) (node (lf 16040452239) (lf 7379454321087469649950) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132620) (lf 270356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399366828) (lf 8707745985290935238668) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13745439023113) (lf 9371765723749927010320) (lf 16510386244) (lf 13745439023113)) (node (lf 3825655833) (lf 7600878305864728363048) (lf 3825655833) (lf 3825655833)) (node (lf 48933972254741) (lf 135250937389092) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654890217690) (lf 1125990076325855246) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 34636696870927) (lf 7527055291976643887128) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 17248911468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440913) (lf 1044926379994693652) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900803498022609028) (lf 3342663) (lf 6125057707475405668378) (lf 900803498022609028)) (node (lf 8560118009301034123428) (lf 6862963500321660567580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 17248124940) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 16509894664) (lf 16577781959) (lf 16577781959))) (node (node (lf 82208726765350394861289480) (lf 3416479) (lf 111061680865316) (lf 82208726765350394861289480)) (node (lf 11879686313) (lf 7896017198347805163550) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 1044917583901630486) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 1126010966912876556) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 32437673631771) (lf 6641530511643681980440) (lf 16778838086) (lf 32437673631771)) (node (lf 9150418326558640242840) (lf 7527082324569524437036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 135251071606822) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720445434923434078) (lf 8707773007988211138574) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 8191210140627843104910) (lf 8855247886883911794712) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548465) (lf 9150566947541339553850) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 7231754255613330292744) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 135253218344980) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217805837) (lf 3424597) (lf 8781532969282489057306) (lf 42334217805837)) (node (lf 59926403915789) (lf 6863008536317934354460) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593524939) (lf 1157536164438687758) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835899593) (lf 891789696731086860) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 7379382255796850196496) (lf 1107993271613292582) (lf 29139004497941)) (node (lf 4094074901) (lf 9297996769550045495326) (lf 4094074901) (lf 4094074901)) (node (lf 8781587041621250719886) (lf 747686059164614682) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107241) (lf 1044913185855012878) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407060603027) (lf 7822131139562495524888) (lf 16510681192) (lf 120407060603027)) (node (lf 4094009373) (lf 8855364992568851546158) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 909835987185123398) (lf 5973385289) (lf 5973385289)) (node (lf 2105597) (lf 16509943822) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 7896044216647034552344) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 882780298318872584) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 6051225692985136201750) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 4630683653) (lf 3506477) (lf 7453367393773962166294) (lf 4630683653)) (node (lf 1035927981531660455) (lf 8043744270026546003992) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127008023109831) (lf 909815644542287880) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105567) (lf 7305649318299359805448) (lf 2105567) (lf 2105567))) (node (node (lf 17043571204107) (lf 3178861) (lf 1108015261040869402) (lf 17043571204107)) (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 141300398063636) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 1125984578633416716) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118207768879251) (lf 7379454313390888255504) (lf 8560199085085080240196) (lf 118207768879251)) (node (lf 135802102669463) (lf 7600842277067709333544) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948553) (lf 1157532867380150308) (lf 16174948553) (lf 16174948553)) (node (lf 1144050110474928310) (lf 8707556835206096961550) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663781805736280076) (lf 9297915701458217795608) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 8855392017465150701620) (lf 8523341879) (lf 8523341879)) (node (lf 14832853195) (lf 137452510781514) (lf 14832853195) (lf 14832853195)) (node (lf 3383707) (lf 747687700647411732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 127553416003606) (lf 40134926016521)) (node (lf 97318121824421) (lf 8043492070646436053020) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 738678858970333196) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 108860778528776) (lf 15638241445) (lf 15638241445))) (node (node (lf 113811198828687) (lf 3252619) (lf 8560172045895129923620) (lf 113811198828687)) (node (lf 131404458745999) (lf 6862963501421172195358) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 16510099476) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1126007668377944076) (lf 1957999) (lf 1957999))) (node (node (lf 84626873552489231146975240) (lf 7896107262643771342864) (lf 8781560015069509140550) (lf 84626873552489231146975240)) (node (lf 8120639529) (lf 9371765736944066543656) (lf 8120639529) (lf 8120639529)) (node (lf 1531274456545656852) (lf 909818394999078950) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 139654822838458) (lf 1125991175837499406) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 52228882882575) (lf 8043564126041450856472) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 8855392018564662329398) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 135255903182958) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 909834881834975252) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006739467) (lf 3162443) (lf 8560027925209495666714) (lf 1006739467)) (node (lf 8560118009301034107016) (lf 6641611578635998052380) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 88520215658510) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 5682236762817187397644) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 3539325) (lf 129753378816036) (lf 79724190736521)) (node (lf 16174686377) (lf 7379517371482252951582) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 1071945232067444758) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317645164718) (lf 129751768203276) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 50031738724379) (lf 7600761203478323494936) (lf 1108013065238806602) (lf 50031738724379)) (node (lf 138001394393243) (lf 9371765739143089799212) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038103) (lf 891820489163980868) (lf 14967038103) (lf 14967038103)) (node (lf 140204578889967) (lf 1126010967047094286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 270365) (lf 7379517368183718068248) (lf 270365) (lf 270365)) (node (lf 1515681) (lf 9371864833728054919240) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 5534662808028219293704) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 13556596756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 81000834017453136196747268) (lf 3424599) (lf 8560181047596826542106) (lf 81000834017453136196747268)) (node (lf 11879686309) (lf 8043600157037493141532) (lf 11879686309) (lf 11879686309)) (node (lf 14631420107) (lf 10805690382) (lf 14631420107) (lf 14631420107)) (node (lf 136905372803241) (lf 9395404812) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 29139004465157) (lf 5829873768000938803216) (lf 8707773021182350671910) (lf 29139004465157)) (node (lf 11363464596172608667668) (lf 8043681222930297585694) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436465229) (lf 909815645750247450) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 135249459838990) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120409073901723) (lf 9150296712871999160344) (lf 1108016366055440492) (lf 120409073901723)) (node (lf 12685107373) (lf 7527091336166825705524) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 1157555959406379078) (lf 5973286937) (lf 5973286937)) (node (lf 3187075) (lf 882787994900283412) (lf 3187075) (lf 3187075))) (node (node (lf 125905424130181) (lf 9371783742546483036184) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907571875973) (lf 88520082333708) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587351) (lf 1071931485487005704) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 8559982887014198624278) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1204357) (lf 3211559) (lf 7305649325995941199894) (lf 1204357)) (node (lf 1026919682362613892) (lf 9298059816646293913624) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 725156514947497992) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 778333) (lf 7305586267904576503816) (lf 778333) (lf 778333))) (node (node (lf 112710479126669) (lf 3375457) (lf 8781559990880253329434) (lf 112710479126669)) (node (lf 15906218149) (lf 7600896313666168111132) (lf 15906218149) (lf 15906218149)) (node (lf 42336231399437) (lf 141304022548494) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 8559964867118130970636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 6198817656675055681552) (lf 8781695105466144456742) (lf 1237015)) (node (lf 12617949348) (lf 8855364983772758523934) (lf 12617949348) (lf 12617949348)) (node (lf 5436448785) (lf 1157555956453589018) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 7453160223793056235534) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983818403986) (lf 6641584554839210524696) (lf 16510730350) (lf 981886983818403986)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 137452242346054) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1071939182068416532) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 7453376400973216923670) (lf 11074117765)) (node (lf 26940786663461) (lf 6198817663272125448220) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200178887) (lf 1071945231127920648) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810593) (lf 7231871349203642138632) (lf 1810593) (lf 1810593))) (node (node (lf 43433863553039) (lf 3244399) (lf 16778477594) (lf 43433863553039)) (node (lf 97318524477583) (lf 9150566931048665137180) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 127552006717460) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1107975677682155532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532435) (lf 7600842263873569800208) (lf 127556503011396) (lf 118208171532435)) (node (lf 1107989974287310998) (lf 7379508369780556333096) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14698586259) (lf 1062939682818326564) (lf 14698586259) (lf 14698586259)) (node (lf 136905775456473) (lf 6125057700878335901710) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990895282853224602) (lf 7600833261072361553944) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 9372026952319524274228) (lf 12819325103) (lf 12819325103)) (node (lf 16846151899) (lf 15570575464) (lf 16846151899) (lf 16846151899)) (node (lf 3178765) (lf 1062939679260966932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 1108015260772433942) (lf 84122371432581)) (node (lf 128104984289447) (lf 6641584557038233780252) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 891801246301208588) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 8781695088973470040072) (lf 16040927463) (lf 16040927463))) (node (node (lf 113261375897743) (lf 3473785) (lf 7453376408669798318116) (lf 113261375897743)) (node (lf 3288670225) (lf 7379481342685233922078) (lf 3288670225) (lf 3288670225)) (node (lf 61028197556239) (lf 738678859641421846) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 108861046964236) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 828750302635278472) (lf 8855364976076177129488) (lf 1108013064970371142) (lf 828750302635278472)) (node (lf 16711622839) (lf 9298059825442386935848) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 1157554857747251238) (lf 1761367) (lf 1761367)) (node (lf 139105067180253) (lf 1107993270002679822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87421577519247) (lf 6715425574329711493144) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 9372080996614564446262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 2105590) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 135253084110868) (lf 3211543) (lf 3211543)))) (node (node (node (lf 5033385995) (lf 3342667) (lf 7231871359099246788634) (lf 5033385995)) (node (lf 1523884) (lf 6862999529118679597084) (lf 1523884) (lf 1523884)) (node (lf 43435877294091) (lf 738678859104550926) (lf 43435877294091) (lf 43435877294091)) (node (lf 1621361844068098120) (lf 1107963583054069772) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 16510124068) (lf 7674638256168252850316)) (node (lf 483381) (lf 7527109338470707314718) (lf 483381) (lf 483381)) (node (lf 122609439694991) (lf 17248206870) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946257) (lf 675618010907705358) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10404224882845128286218) (lf 6420178589958019465240) (lf 16510435402) (lf 10404224882845128286218)) (node (lf 4094124085) (lf 7379508373079091216430) (lf 4094124085) (lf 4094124085)) (node (lf 135804116066455) (lf 1071964474259128388) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881518900173848766) (lf 1126027459721756686) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1319065) (lf 8043600154838469885976) (lf 1319065) (lf 1319065)) (node (lf 9445588753034933305504) (lf 9372026965513663807564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 8559928836122088685576) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 15838576660) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 1107975678353244182) (lf 1409359877)) (node (lf 1324087980348211239) (lf 7896134288639582126104) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 141296371138568) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 1107967980832210952) (lf 729169) (lf 729169))) (node (node (lf 112711552966797) (lf 3490145) (lf 8707908122574102265882) (lf 112711552966797)) (node (lf 97318390243469) (lf 8855274910680699322396) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 141297579147284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 6051225687487578062860) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 7379409277394614468624) (lf 130853024677926) (lf 47832447049751)) (node (lf 4228309031) (lf 8043744273325080887326) (lf 4228309031) (lf 4228309031)) (node (lf 14027448525) (lf 135250736005146) (lf 14027448525) (lf 14027448525)) (node (lf 140204310323383) (lf 1107967981234864142) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 33537051025429) (lf 7527028270378879615000) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 8855355988668131672116) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1157555959674814538) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 747682203089190932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1107994370051194902) (lf 1122313)) (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 725157614727577612) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 7305793433487435923464) (lf 2105553) (lf 2105553))) (node (node (lf 43433863667727) (lf 3375473) (lf 7453232293481722200100) (lf 43433863667727)) (node (lf 16040452263) (lf 6641584558137745408030) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 141303082745876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 1107976777193799692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386419859607) (lf 8855247882485865283600) (lf 130855037943876) (lf 963870386419859607)) (node (lf 1515577) (lf 9297969753449839362088) (lf 1515577) (lf 1515577)) (node (lf 14631469202) (lf 11007172644) (lf 14631469202) (lf 14631469202)) (node (lf 1153058409375531192) (lf 8560027918612425900046) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 17044242358287) (lf 6715398552731947221016) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 14698504347) (lf 137454524047464) (lf 14698504347) (lf 14698504347)) (node (lf 3293455) (lf 137449959620628) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261177481) (lf 3211591) (lf 16510009366) (lf 110512261177481)) (node (lf 128104447385737) (lf 8043537106642709839900) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 1157554856002420748) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 1108015259832909832) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3219847) (lf 1126008769500200996) (lf 26939175854089)) (node (lf 11879702697) (lf 6715425577628246376478) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465358) (lf 882794047717539862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 8781559983183671934988) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972878685320454280) (lf 6198808653873847435288) (lf 130855172161606) (lf 972878685320454280)) (node (lf 12416524441) (lf 9150666016837537234984) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 11141390374) (lf 14564384967) (lf 14564384967)) (node (lf 9445872513899808129212) (lf 108861181181966) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7010483411371519295630) (lf 7822230218754297856024) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 8043708259921224646714) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 17249026294) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 1062958370958917652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 24740957921293) (lf 3359055) (lf 1107976778133323802) (lf 24740957921293)) (node (lf 59926672416805) (lf 8043591149838238384156) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486237360156401674) (lf 891801246435426318) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132506789404841) (lf 738667307118788620) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237139) (lf 6198790635077291409424) (lf 8560172046994641551398) (lf 1237139)) (node (lf 3825639461) (lf 8043618172535514284062) (lf 3825639461) (lf 3825639461)) (node (lf 131405532684431) (lf 141304022614038) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 882783596853755918) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421711769747) (lf 7379409281792660979736) (lf 1108015266275360872) (lf 87421711769747)) (node (lf 4094074925) (lf 7600959373956556062766) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 17248583748) (lf 5973401673) (lf 5973401673)) (node (lf 1056889) (lf 1126029658745045006) (lf 1056889) (lf 1056889))) (node (node (lf 1315075283132653572) (lf 9371765728147973521432) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459208065542299652) (lf 9150666037728258162766) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6375989279) (lf 675614712372822024) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 2015252) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 2483134469) (lf 3391789) (lf 8560036930209727168534) (lf 2483134469)) (node (lf 100617059377319) (lf 9298086838244058185752) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 747686057956655112) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 84671522357256) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453732493) (lf 3211625) (lf 1126027460527063066) (lf 918828892453732493)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 91268122460180) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 8781343810401557757964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1252047979033116695) (lf 8855148803294062952464) (lf 137455463612454) (lf 1252047979033116695)) (node (lf 11437260579666835849238) (lf 9371927861033094037534) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14027432137) (lf 747687708901818404) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371723958) (lf 7305604285601620901902) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 85835946946058649289785356) (lf 8043537104443686584344) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341883) (lf 8855364995867386429492) (lf 8523341883) (lf 8523341883)) (node (lf 51133398212635) (lf 135253487525962) (lf 51133398212635) (lf 51133398212635)) (node (lf 3482023) (lf 1062934181702746132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852209157) (lf 3408193) (lf 111060741341206) (lf 40133852209157)) (node (lf 57727112224777) (lf 7600770212876601507868) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 1157507577001721868) (lf 57729796874309) (lf 57729796874309)) (node (lf 1884388) (lf 1107993269600026632) (lf 1884388) (lf 1884388))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 1125991177313894436) (lf 9961593105864873598986)) (node (lf 105015105872015) (lf 7600815249972386922526) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 1318932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994217999302828) (lf 8781532961585907662860) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 31337759301653) (lf 8043618164838932889616) (lf 16778821700) (lf 31337759301653)) (node (lf 8120639543) (lf 7896026211044618059816) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 882796797234806822) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654890217658) (lf 7453232281387094294542) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 52228882915343) (lf 7600842268271616311320) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 7822347328837284118582) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 137454792482924) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 11140382740) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294115631236) (lf 3424585) (lf 7231862351899992031258) (lf 900812294115631236)) (node (lf 8560081976655523119240) (lf 7822194192156302082076) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 135250735890444) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 16778330120) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 1107996570014007332) (lf 82209907429036952849072140)) (node (lf 11879686289) (lf 8043591150937750011934) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 1044923634303172630) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 127552744914956) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50029859676187) (lf 6715317487938654404632) (lf 137455463874630) (lf 50029859676187)) (node (lf 1531963) (lf 7822230229749414133804) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 141303754309670) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720445434923434046) (lf 8781559984283183562766) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 8191210140627843072142) (lf 9150395792063801491480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 76974940848136) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 1044946171204288532) (lf 3473689) (lf 3473689)))) (node (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 107762474844186) (lf 80999653353768227677749252)) (node (lf 11068316686594672459788) (lf 7379517370382741323804) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119860593524939) (lf 1044923633766301710) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835899561) (lf 909804095509004300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 7526956208386795044880) (lf 1126007670122774566) (lf 46731190542357)) (node (lf 3557072917) (lf 9371783745845017919518) (lf 3557072917) (lf 3557072917)) (node (lf 8781650092566125297806) (lf 1157516374034399258) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 1062927584632930318) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073885339) (lf 7895918115857467949080) (lf 16779116648) (lf 120409073885339)) (node (lf 8389107757) (lf 9150512897748741242926) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1157536168196784198) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 16778379278) (lf 2105593) (lf 2105593))) (node (node (lf 95119098552453) (lf 8043618169236979400728) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 9372063014101892137072) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 891787497707831304) (lf 17114587355) (lf 17114587355)) (node (lf 3490079) (lf 6125012669280108625942) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4630814725) (lf 3522861) (lf 8560172038198548529174) (lf 4630814725)) (node (lf 126455515512999) (lf 9150548914451132366872) (lf 126455515512999) (lf 126455515512999)) (node (lf 1035945575865450695) (lf 1044923633363648520) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1826977) (lf 8560027915313891016712) (lf 1826977) (lf 1826977))) (node (node (lf 25839664226315) (lf 3244397) (lf 1126029659550351386) (lf 25839664226315)) (node (lf 91277957943850287122137102) (lf 8043708243428550230044) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 108862456250388) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441399271468) (lf 6125057699778824273932) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 100615985504407) (lf 7527028265980833103888) (lf 8781560013969997512772) (lf 100615985504407)) (node (lf 135802505322663) (lf 8855220874082240544808) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 891802896977936420) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 8781343811501069385742) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 9371702677753190219800) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 9298113875234985246772) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 141304023040074) (lf 16846135515) (lf 16846135515)) (node (lf 3178761) (lf 882795691481792532) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 1108013061749145622) (lf 40134926082057)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 1157515273583230988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 1107994369111670792) (lf 15906676933) (lf 15906676933))) (node (node (lf 95668115996815) (lf 3375481) (lf 8781532974780047196196) (lf 95668115996815)) (node (lf 8781505959783715618958) (lf 7527046288075924013086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104534087) (lf 17248993300) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574799) (lf 7453376395475658784780) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252200188107210772) (lf 8043681215233716191248) (lf 111063962566726) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 12544200349672429617172) (lf 1157536166049300518) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2072701) (lf 7305793436785970806798) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431767) (lf 8855220865286147522584) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 9371900852629469298742) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 141303754899566) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 1044942872669356052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1812045835) (lf 3195211) (lf 8781388854094412939290) (lf 1812045835)) (node (lf 12550791341) (lf 6862972507520915324956) (lf 12550791341) (lf 12550791341)) (node (lf 8560262142083443769480) (lf 675618011645919246) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 6051171644292049518604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 97316511015053) (lf 3359103) (lf 1108015261711958052) (lf 97316511015053)) (node (lf 16174686353) (lf 7600878300367170224158) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 1157555956185153558) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788145326) (lf 130851279847436) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 32437673615371) (lf 7895909108658213191704) (lf 129755928952906) (lf 32437673615371)) (node (lf 16845889723) (lf 8043618180232095678508) (lf 16845889723) (lf 16845889723)) (node (lf 16577650887) (lf 909834887673495620) (lf 16577650887) (lf 16577650887)) (node (lf 140204578889919) (lf 8707908115977032499214) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270361) (lf 7527091320773662916632) (lf 270361) (lf 270361)) (node (lf 2105529) (lf 8855365006862502707272) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 6051171642093026263048) (lf 16980353181) (lf 16980353181)) (node (lf 3244315) (lf 135253486813204) (lf 3244315) (lf 3244315)))) (node (node (node (lf 86321394720901) (lf 3359067) (lf 8707755000186771390490) (lf 86321394720901)) (node (lf 11879686285) (lf 8855256896282189807644) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 17248141326) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 135249325621260) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 6198808649475800924176) (lf 8781559997477323096102) (lf 46732801187861)) (node (lf 103366442524836) (lf 8043699237328807100446) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965263) (lf 1044923634571608090) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464106941382832) (lf 137448483094542) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073868947) (lf 9297870665461944008728) (lf 1126030764564922476) (lf 120409073868947)) (node (lf 12685107357) (lf 7896026217641687826484) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 13288874054) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 891795194289242132) (lf 3195139) (lf 3195139))) (node (node (lf 125905692565637) (lf 7600959361861928157208) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 88520216551438) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038111) (lf 9126969352) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 84672461881366) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1196164) (lf 3227943) (lf 7453223278585886048278) (lf 1196164)) (node (lf 1026919682631049348) (lf 7600977376260437671960) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276696404100) (lf 1157502079175065608) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 778329) (lf 7453160220494521352200) (lf 778329) (lf 778329))) (node (node (lf 112711552868493) (lf 3408225) (lf 111061009776666) (lf 112711552868493)) (node (lf 12684992653) (lf 7822257242551085383708) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710733) (lf 88520752545812) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 8707538819708075819020) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 30238650343447) (lf 6346391609265000529936) (lf 127554489745446) (lf 30238650343447)) (node (lf 103366442524836) (lf 9150512888952648220702) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965257) (lf 10805788698) (lf 7583965257) (lf 7583965257)) (node (lf 136905775440055) (lf 8559964868217642598414) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 981886983952621714) (lf 6715371531134182948888) (lf 16779165806) (lf 981886983952621714)) (node (lf 12684992669) (lf 7600977391653600460852) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 141304023007302) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 10066509844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 8560181045397803286550) (lf 13221601413)) (node (lf 31338833174565) (lf 6346391615862070296604) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 10805641224) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 8781397851398063046664) (lf 1777873) (lf 1777873))) (node (node (lf 25840603750411) (lf 3285391) (lf 137455463514138) (lf 25840603750411)) (node (lf 131403519221927) (lf 9298140883638609985564) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 129749620105236) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 1125990076191637516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 819742003801809042) (lf 8855220860888101011472) (lf 1108013064836153412) (lf 819742003801809042)) (node (lf 1107986675685179542) (lf 7527082322370501181480) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14698602643) (lf 1157554857613033508) (lf 14698602643) (lf 14698602643)) (node (lf 1153058410315186360) (lf 7231862345302922264590) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 7822194189957278826520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 14967070875) (lf 17248878696) (lf 14967070875) (lf 14967070875)) (node (lf 3244301) (lf 1071946878649925652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454789) (lf 3293509) (lf 1126029659281915926) (lf 92918464454789)) (node (lf 101716168335497) (lf 6715371533333206204444) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035271) (lf 909815644810723340) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 127552476479496) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3506553) (lf 8781541981979301953572) (lf 1187857)) (node (lf 7583703081) (lf 7600842271570151194654) (lf 7583703081) (lf 7583703081)) (node (lf 61028197523471) (lf 738672810918182934) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 1107994369380106252) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 972865490711134344) (lf 9150512881256066826256) (lf 1126027463479853126) (lf 972865490711134344)) (node (lf 12416622761) (lf 9371864816135868874792) (lf 12416622761) (lf 12416622761)) (node (lf 48934106488855) (lf 1071947981584711718) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067180221) (lf 1126007668512161806) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592731) (lf 7379508360984463310872) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564861) (lf 8043681238323460374586) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 2048161) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 137452107366420) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155085) (lf 3391821) (lf 7305658335394219212826) (lf 1155085)) (node (lf 1523886) (lf 7379508363183486566428) (lf 1523886) (lf 1523886)) (node (lf 1486237360290627659) (lf 747686058359308302) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361844068098088) (lf 1125977981563551756) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252850312) (lf 3539327) (lf 16778559524) (lf 7674638256168252850312)) (node (lf 483383) (lf 7600896314765679738910) (lf 483383) (lf 483383)) (node (lf 131405532717199) (lf 135250735972374) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 693632409685622798) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10404368998033204142090) (lf 6641539518842936737816) (lf 16778870858) (lf 10404368998033204142090)) (node (lf 4094124077) (lf 7600878309163263246382) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 13153894433) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105473) (lf 8781713106670514438158) (lf 2105473) (lf 2105473))) (node (node (lf 1319057) (lf 8855256894083166552088) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9372062994310682837068) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 8707502788712033533960) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 135255768793108) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 2483101701) (lf 3424553) (lf 1125990076862726166) (lf 2483101701)) (node (lf 161631296618535) (lf 8043708241229526974488) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 725162012505718792) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056857) (lf 7231817306008113594376) (lf 1056857) (lf 1056857))) (node (node (lf 774704907479523460) (lf 3514795) (lf 8781695098869074690074) (lf 774704907479523460)) (node (lf 103915460010125) (lf 9150422815860589019164) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 90170758299668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 7231817308207136849932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252030385236410391) (lf 7526983229984559317008) (lf 1108016361357819942) (lf 1252030385236410391)) (node (lf 4228309015) (lf 8855419026968287068190) (lf 4228309015) (lf 4228309015)) (node (lf 14027448521) (lf 141303754211354) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 1125982379744346126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069845) (lf 7600815246673852039192) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341815) (lf 9298077846437966217268) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 13557309514) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 882790193923571732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 8560199059796312801302) (lf 13745036271621)) (node (lf 26940786647049) (lf 6862900449926877265948) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 88520081440780) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 8560172030501967134728) (lf 1712289) (lf 1712289))) (node (node (lf 9961448981879765196810) (lf 3408241) (lf 8781397866791225835556) (lf 9961448981879765196810)) (node (lf 12819226767) (lf 6715371534432717832222) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 130852689133588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 7305793435686459179020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851410) (lf 7379517363785671557136) (lf 1108016363371085892) (lf 963870386419851410)) (node (lf 3825655861) (lf 7379517376979811090472) (lf 3825655861) (lf 3825655861)) (node (lf 14631485586) (lf 11006910500) (lf 14631485586) (lf 14631485586)) (node (lf 139105067032763) (lf 90169483231246) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 6862972505321892069400) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 9371846809433940754486) (lf 17114325175) (lf 17114325175)) (node (lf 16846119067) (lf 141304023285864) (lf 16846119067) (lf 16846119067)) (node (lf 3375377) (lf 882796790993436692) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 16778444822) (lf 110512261243017)) (node (lf 128105521160329) (lf 8855193845887406506012) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 1071945231396356108) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3375485) (lf 8560199067492894195748) (lf 44531361898505)) (node (lf 11879702673) (lf 7379508364282998194206) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929432590) (lf 891801246972297238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 111060070252556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269787) (lf 6346382606463792283672) (lf 1108016363505303622) (lf 1269787)) (node (lf 16711622825) (lf 9298239969427482083368) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 11141128230) (lf 16577667287) (lf 16577667287)) (node (lf 1153060608667254972) (lf 1107994369514323982) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8191075032088930599054) (lf 7896017195049270280216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105535) (lf 8855364999165921312826) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 5239505895649074839560) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 1071965570347876372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42333143965709) (lf 3457359) (lf 7453367395972985421850) (lf 42333143965709)) (node (lf 33538124849165) (lf 8855247889082935050268) (lf 33538124849165) (lf 33538124849165)) (node (lf 1486237360290619402) (lf 909815644944941070) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 128108608430249) (lf 747674506507747340) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1269907) (lf 6641512492847125954576) (lf 8707745999584586399782) (lf 1269907)) (node (lf 3825639445) (lf 8855274911780210950174) (lf 3825639445) (lf 3825639445)) (node (lf 8781650092566125297862) (lf 738678859909857306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 891790796242714638) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407194837147) (lf 7526983234382605828120) (lf 130857453863016) (lf 120407194837147)) (node (lf 4094074909) (lf 8855337970971087274030) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 135253084872772) (lf 8120901719) (lf 8120901719)) (node (lf 1056881) (lf 130851414065166) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681179164676) (lf 7379535382582227583000) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1459212463588810756) (lf 9372026969911710318676) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523603999) (lf 738665108095533064) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 2048020) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 4630618117) (lf 3440941) (lf 8707610882799672016918) (lf 4630618117)) (node (lf 127005338443943) (lf 9371873814539030609944) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 882794046778015752) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827033) (lf 6125057697579801018376) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453707908) (lf 3309929) (lf 8781713113267584204826) (lf 918828892453707908)) (node (lf 26941189316623) (lf 8043699236229295472668) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 141298384551956) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868428) (lf 84671790792716) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 87421443301523) (lf 6641584550441164013584) (lf 108864805060676) (lf 87421443301523)) (node (lf 101717107859607) (lf 9372026940224896368670) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948557) (lf 1157516374705487908) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371592886) (lf 7453178238191565750286) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 85837127537679366701088780) (lf 8855193843688383250456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 9298086853637220974644) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 135253487263818) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 10334978068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 1107996569074483222) (lf 22541666230281)) (node (lf 89464347826477860678582280) (lf 7822131141761518780444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57730333745221) (lf 725164211797442572) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733))) (node (node (lf 113810124972175) (lf 3506545) (lf 7305793448880598712356) (lf 113810124972175)) (node (lf 131404458746023) (lf 7895963155152276619294) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898083468) (lf 1056788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399170220) (lf 107761535320076) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 31337759301641) (lf 7600959357463881646096) (lf 137455463858244) (lf 31337759301641)) (node (lf 8120639541) (lf 8855256902879259574312) (lf 8120639541) (lf 8120639541)) (node (lf 12544200349672429617172) (lf 891803996489564198) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1144052860663316666) (lf 91268994875406) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431771) (lf 7822203197156533583896) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 7896134305132256542774) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 15973228654) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 135251070599188) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652502148) (lf 3457353) (lf 7305649328194964455450) (lf 900812294652502148)) (node (lf 8560118005452542083208) (lf 8043555121041219354652) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 137449759145996) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 137455463366664) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072136) (lf 3473789) (lf 127554355527716) (lf 82209907429036952849072136)) (node (lf 16174686381) (lf 8855247890182446678046) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 1157552657650221078) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788341966) (lf 1108013061078056972) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 32437539397643) (lf 6862891440528599253016) (lf 8781695125257353756746) (lf 32437539397643)) (node (lf 12685107355) (lf 8855247897879028072492) (lf 12685107355) (lf 12685107355)) (node (lf 14967038151) (lf 137450094862374) (lf 14967038151) (lf 14967038151)) (node (lf 1720445434923302974) (lf 111060204470286) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1318945) (lf 9297969744653746339864) (lf 1318945) (lf 1318945)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1107962483273990152) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 1062960569982205972) (lf 3490073) (lf 3490073)))) (node (node (node (lf 81000833945388945089052676) (lf 3490133) (lf 1107993270807986202) (lf 81000833945388945089052676)) (node (lf 11068532865974057410572) (lf 7527091322972686172188) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13826097355) (lf 1062938032275816462) (lf 13826097355) (lf 13826097355)) (node (lf 128108474212521) (lf 1044912086343385100) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29138736029701) (lf 7600743184681767469072) (lf 108862791794726) (lf 29138736029701)) (node (lf 31339638464533) (lf 7600959365160463040542) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 882794047985975322) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014928) (lf 1071934784021889038) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 102815008776339) (lf 8043492068447412797464) (lf 137455464153192) (lf 102815008776339)) (node (lf 8389107741) (lf 9150666020136072118318) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1044943976006484038) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 137455463415822) (lf 2105585) (lf 2105585))) (node (node (lf 125905692598437) (lf 9150422813661565763608) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 9372081028500401651824) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 909801896485748744) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 7231817313704694988822) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 9463472261) (lf 3506479) (lf 107762206408726) (lf 9463472261)) (node (lf 126456052383911) (lf 9371909843336049639448) (lf 126456052383911) (lf 126456052383911)) (node (lf 117661570236615) (lf 1157552656710696968) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 8781388844198808289288) (lf 1810649) (lf 1810649))) (node (node (lf 43431850270731) (lf 3309933) (lf 130852219371546) (lf 43431850270731)) (node (lf 11879702695) (lf 8043735265026314502172) (lf 11879702695) (lf 11879702695)) (node (lf 130306960629963) (lf 111061479538708) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091621) (lf 7231862344203410636812) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171548823) (lf 7600815242275805528080) (lf 111063828348996) (lf 118208171548823)) (node (lf 135801968320663) (lf 9150368779262130241576) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948497) (lf 909817295487451172) (lf 16174948497) (lf 16174948497)) (node (lf 1693423836756377656) (lf 84671925010446) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 121506572230797) (lf 6420241640352802766872) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 8855419039062914973748) (lf 8523341871) (lf 8523341871)) (node (lf 14832853147) (lf 1062977066213671016) (lf 14832853147) (lf 14832853147)) (node (lf 3211529) (lf 891802890870751252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143287027277828) (lf 3547567) (lf 1126027460258627606) (lf 9740205143287027277828)) (node (lf 92919941079177) (lf 9150296715071022415900) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 747686058225090572) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 8560199052099731406856) (lf 15906676901) (lf 15906676901))) (node (node (lf 113260302041231) (lf 3408249) (lf 107763145932836) (lf 113260302041231)) (node (lf 3288719377) (lf 8043555122140730982430) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556295) (lf 725164212468531222) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 8560181039900245147660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84628054252200188107210760) (lf 9298059812248247402512) (lf 1107996572295708742) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 7527172394363048755240) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 1044926383820439590) (lf 14564368581) (lf 14564368581)) (node (lf 1711438235534327868) (lf 8560172033800502018062) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 86441664369572614550798358) (lf 9150368770466037219352) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 9150666024534118629430) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 137454926700654) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 1062957271447273492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3244363) (lf 90170288537626) (lf 5033271307)) (node (lf 12483674284) (lf 7379481341585722294300) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443753096) (lf 725162012908371982) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 7453124193896525578252) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 97316511015049) (lf 3383707) (lf 130852890460196) (lf 97316511015049)) (node (lf 8855234388183685070992) (lf 8043600158137004769310) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717255) (lf 10066599958) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712428351662) (lf 16509927436) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 50029859659787) (lf 8043483061248158040088) (lf 1108015264262094922) (lf 50029859659787)) (node (lf 16845856923) (lf 9371864818334892130348) (lf 16845856923) (lf 16845856923)) (node (lf 14430036119) (lf 1044942876494856260) (lf 14430036119) (lf 14430036119)) (node (lf 140204310388927) (lf 8781695092272004923406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 270353) (lf 7600878297068635340824) (lf 270353) (lf 270353)) (node (lf 1450145) (lf 9150512912042392404040) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 7231763262812585050120) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 1071984262045827092) (lf 3277083) (lf 3277083)))) (node (node (node (lf 95117487743109) (lf 3440987) (lf 8781541976481743814682) (lf 95117487743109)) (node (lf 15906250925) (lf 9371765730346996776988) (lf 15906250925) (lf 15906250925)) (node (lf 44535388921925) (lf 135250735906830) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 137448348876812) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182836931263069331460) (lf 6862891436130552741904) (lf 111061815083046) (lf 10182836931263069331460)) (node (lf 103366442524836) (lf 9371864810638310735902) (lf 103366442524836) (lf 103366442524836)) (node (lf 5436465169) (lf 1062938033081122842) (lf 5436465169) (lf 5436465169)) (node (lf 9445818463007429755056) (lf 5682272792713718054926) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 837756402579759250) (lf 9371657641756916432920) (lf 16510713964) (lf 837756402579759250)) (node (lf 16980091067) (lf 8855256909476329340980) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 17248600134) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 909809593067159572) (lf 3219847) (lf 3219847))) (node (node (lf 810742502202318980) (lf 7822320290746845429784) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747289221) (lf 10805583892) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587343) (lf 135249057185800) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 1107970180795023382) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c41a4ea98eda14f44388ea58f223a7645f871e9cdf0e8c1d2920e8fbb22ec3ee4d1b866e47b2556cd1b1a320f923c3c639080d0e5e3c381ad029e0414017803101320034008800b001e00241cb91f10792489c55689611cde08f47364aad86920d341a18aad15623aa40ff8e9d1d4a087a754cea91d3a097410d8ea58caa3a92754c2050c661904754825d0435488e32b8634a3e300b4017810524460024007800b002200340ef8031072e03343c391f11cfe39bc154924586ba099a0a2c105028947c60d691f084eb1fa43ca881904e9490633f872ca3e348444b0924112c60dcc9218c311cda30bc737823b07ca0e144be85c904ea06748f88818a48739c47368641040d49061698c311cda30bc14083e4a4370b4c1c081f3187b30f461d83e4a42304149154397831206b40a78105006600bc01880cd03be031c04c800d001600b4004808f0122486c19683c907a20f74913924112c20d1c1a0896712d20b8490f825d051625941cb9201242149061ed923f869a48f6559923b8b1e051a90dc0c70312023c04c922324360f2c1e6814512c20a0c128825b0552192c11092398746099a908d21112f9486e0a7827d050e0a0c90d825104b6192c91a896d246f19dc31a523583ca483431483e49057067417d87e7118620aa914c009000d488e0a7809903c207340a7922302b648a2917c1f3245d2ab61a4834d06862ab41708aaea467192c31a52318c6e18d2917c38105fd48b616983e4a45707940a25229879a02640e783b10c2e17dc300920d13760294507522783c20732912c3f308bd488e1e68099039e0e9c1d886170c024834910c9f1014a26ba90fcab1069a25aa90ec4c1081d325e3f583c50f2e20ea5a2cc93192e0f920a5c99b02962d1290dd219039a0f944b08629241948660f081e512c1485e562814b12c9485639c92138ee648462ec874ea41f195c110414b83ca163c0a5520d83ca052a905c657084948260f083a70399481e05a846b0f531ea4466885ca40b02d48fc884ea407193c31a520186ee47b28ffc64d0c6947f605a91fb900e47e645d87aaa3ef190431a51f58eb6193438d51f38ca61092246c463091947c645a87e88eb31da42f58758a3df1da43ac51ed8ed617241e2819d106a47ae46987e4a3d31dbc37791e7878a22cc45a88388f0f06b4017803106221e1a404c8d3115d1f26141808e8f0f043c3e4878710120842436c8df10d9226e465889aa3cb20248f1c8a70f9147863168623000e008c8efc01f096d47761f083d70052009c14951db8c5a0f8c1f0808701c947368e6840ea3b3220c42851c1a38211ba3c0c7810005475e3fb880282d3004c0b4800323ab46fc3ee478b80061e263c58788a36346c4207477b8ef637123c7c78f10191dee3bd82090c9a2da28e9c78f10a5474646687a8a39f157c09751cd90a2220c40551cb8046001a8e4c1ab025d2efe3bb87750cc2198c5df485f9176217a3bdc7730ee21dec39948018f1e20028e3c027093a10228e1c05d0316004c03d51b78eee1dcc8db51a1800646840f847bb91961eea0b4c18b02d146de14286b299e3110c3404c3989361ac25ddc29b04251dee104877b176b2da46e24b7f885a103a5bdc027000d2da63ba877107ba0f3c38987150ac20c82598c18b0026040a3bdcbbb0b561dcc3b887350412164c6dc877b187233c41ee83cf16620c8c34686230c5a12cc1eb83e3034e342c6c88c531972121c0c58a7696632dec2d587730ee21cd42c98db90ef618b41048c3919e218cc3ba861b0ca6191c2778b7f0e2e2ed42a2852116d2008410483dd07c2096434686230c5a12cc6c88c531852369c243822d16612da61758777040a081c111825d04222da440487870f92044c5c0c0f919712dfe1ee83cf06421c4407691b70a552dee2d587730ee21cd42c98db90ef61a34311862d041230e467884b307ae0f741e791c306022eec5bd832306421c44076852a96f71ddc3b98b7b16fe1a3c5c04bbb86120c446e28bb58eea1dc438b856119c92016466880504212da65da8b690d822eea8e1c5931b721dec61c8525236f001c8d3c6290c4600a42a1482385d2084c8ca88229a030c446744cf18c660f741eb8025050632361808206987337146c882090eee18b430d83e107ba194c32384ef1afe094c8db8da7097e1b8c5a4477b8ef63642410c8210fef232c3fb477b8c660d543bb877318721dec23e8cf098731ddc3b9806500be340461c828b0d651dee31987770ee611b442d885f10c21dec3c187870fee1e043ef8c8d19e31ac46d94c8d8c660824316862307c60f841eb83cf034a323425984ad195a009c6788263011e0af406d91a7184533c61418d270032000a646c7770ee61acc13482850516470c6788c8d0032471617a81f0a38705a465c818b18a51e9646587a4904b229c41251c18006217c8dfc8bb0f0146f68ca820ea37700740f651ada35a0fb2431c88310c546e6032846ea36f34c41158da6a36b11bc8d9c4132363466442e51af88da0fc48d6c85b1083232c42051ab8eea1dc42ae8712a353036c06051a7801a000a8d2c1ef2347000c8d0c7f711961de28cfc01900ca09cc243818b00f5467624183f0a3371dfc4028212a333233442651978abe14ba8cac8cd1009464e25f8412a3231ddc3b882ad0db1463e32a8714a31b141c16386610ddd) (ReplayFast.packedGroup 6 0xe7c947929112d64a4e1b291eca523078c1be83a307c94a3e1cf83370eda0b4c16d896312f20db435f925aa4c7143c0f185f9082a18c422e845b0bae176c931414583c6051293ac3ab24e94a3628783dd07b21da43b6876f133a26644cb86d5251719e437e523b820a48ea944c6410409259605280a312c94a1e1d283e4a50b0fcc22d528383e60bf2940c5f30c6149a69349242a4fb0b4c93e527f8a1e17cc92c8c970c6211c42c38408a4fb07cc1c0924aa4f717c431846ff8eee146c37f527787e6174c25752738cde48da15bc5f30a1e0f3c1e685cd08e218c427a84f108960adc12c4e6b8eee1bfa4adc95b1cd549a605280a3242d49662e585cd0811492e6488c8f07c948b63ba922ca48f0e941d59270a48725c405089b49cd70734063800d0016003c0048e6aa47f20d41e252218dc61b12752c10d13bd325e2878c970c6126b64b480a1135939ae7c587c91cd5288e51180a501462b12511caf701422db24a8c5850b1614aa0e3c1cd020a00bc0188099001a0044005800f00123a940e383c9244e288c4a851ed8eae275692c83c492a3041404c81e1079207542fb85df03be2754082809903c20f240ea86030bfa031c1a0834f0e2e0d1c9218fab050639f213ac1f304b5071e4a88275078e07848f68615038e06928f6c95103c2041404c80091446073a4fbcfab1cfa07cc049495184ea0ed41d683a7071a3a940e6802f006203340ef800d001625444a6899d1312261c3b4836913ee06524a8c2751d4a07840e68105006600bc0668099001a002c4a8860112b6073a4a8c3b507620eb41d383cf071a25424adc0ef245125460ef895b2496491c91089510ed20da40ca87e50f2220d41e2833523da48b62c69240a3db284c05289be9a3703bc0034c97888213c213ac105013200249138275144705b400349fb86223eda13ac105013207840ea85f70bbe3a940e6802f0062077c006800b04ea27564a689950b7a49dc0cb4275801e002c00680cd005e04140e68ea513aa09d404c922703c207542fb80ef030927de1858c9684eb02640f081d50c02186c0ef837907ca0b4c166895113ee0dcc13a819493ef267c05289a493ab041404c81e103aa180c2fe85f70bbe3a940e68033005e00c406781df001a0044005800f005a002493989f913aa26144a68999132a264c1b7923e93ab00bc7528105013207840ea8603001200b4007800b0022003406780cd006200cc0e6927313f217f42fb861b0bbe077c063926913ee27524fcc7690eda288a4fbc105013207840ea86030bfa0c9419086550e252756921922d06c627541c489f705c227b44f4895513d60e5468d49f792ae27dc4ec89fb13f20cdc1cd91ec93ab27444a989cf13aa48fe2de81950ade48fa93cc799112149ce082809903c207542fb85df03be49cc4c2894d132a0dbc0ca85bd24ef1f8c3cd887d0b3149ce04c81e103aa18042fe861b0c32185c063926924e6492c9389275842a0c82939c67f08ba47cc395527193b6271c17089eea4d3078492182d306f60f92921c08f24853a960f08105013200b475283c903aa185c0a3525d8f26230291fc6130fca234c4434ea583c205123e2c5b7247d1dfe4698814872f094412d864b044107360828033005e00c406781df013200340088001029e06b41cb81cd07920f441ed92271d4a252c4b0834706820d3c4b3896912f61db417081650fb61dfc3e28111034a49562da85d10bae25dc4b9923f8bc249c2908c3f301253a961ed8105005a48fa1e0c76d05f63a9441441cd872e06b40a78033005e00c406680cf0022002c007802d242207344a5896112da078c92a83c707960f3c1e081a50bae176c2ee897312de25f418381f312c60dd42df926912f2146c33e86ff0d1a497229dc1e30bb602340d343c1a4aa0f1c0d6802f005a0044006814f072e48440e6894b03c6259c0d285b50bae176c2ee897312de25f41e0876b0e7e23543c988730a7549c62b585378c2614dc443926f91a621c2446c797111a184a935c3a524d625aa1e0c5bf24aa0e340e6802d03be033c01781ad072e484400083c106ca25ac0b283a90fb625fc3bf87c5022215ac2f4926d8c2622143cd88dd0ead49ae1d582e112d149560d6802f005a003c0058011019e03340188033029e0e5c90881cd1296078c4b68961001249541c181a50bae176c2ee8aad12de25f44b1837524bd49a62df869324b9486e30b84f0902f1dcc3ba877712fa25ec4bc85c106ea15d4348853d04f221cc4618816955b0e0c169921b03e60234556825b24c719dc2045255805a003c0058011001a077c06780cd006200bc0a781ad072e48440e68961129600244b3925524c60e1c7d4820724cf19047e1526587e6150a931c1e3034a0f942ed85dd05a625bc4be896306e2497a930c5690b1a161c4bd8973066e1704754525f8b8a1a5492ec2790922206c435c88f10d5496e1e291ef24b320cc92bc8df11b94956006800f00021d9c3b887730eea25fc4be897b06e20cdc17d88290f2220d41e283950736059408792538fb6494646687c4a49f1d9c3b887730eea25fc4be897b073e49361b8833723e10736016802f029e0e5c9088105013207840e681cf07620f1c30a8601034a2542925c9b1014a27f2924c8d31051491e4e180a5142d256e4d680a513bd25464a880a512b547c617d83c51052)) (q (ReplayFast.packedGroup 6 0xd0c13a814b165e04345a18585028d09d61a681e3020a48f20a5c1e3247505164ad81c7020a00cc0178031019a033c0ef80c701320034008800b001e00b40048275028a25844c580a1037206ec0518983131e0adc1c687670ee61dd40a5899910660e6c4c848338eee265c6188c91193619041f98203131a0a443478cac871b0e3441989910a6e187c2c089930f8a2ab44ca48338706143c0f185d70b0e18c40d485f9132604344c383ab07ca0b2c04983f308be3e7431d8202856f04144c282b70ece1dcc3ba814b249a266215bc9851316143c0f1838d056e264429b85690c2e187c2c0858d132626643e28337132a3aa42e085bf1336263423884f1192e12b420b879b8d5218d229bc9910a1e177c29b89950f8a264a15bc98b0b0e0ada1c6c76d071a266229bc50f03c617e420a863108ba116c2ed863908110e3628787690ede26744cb86d505a24a2a15bc98b0a1e078c08285d70c6217e44c9810d130e0eac15b83e50596175c0f19265012606a215bc5d713160d8c1c3838b1302052c92f9265131909d64ad81c7020a00cc01780cd03be0034007802d028a09d44b680a1037226c415b838306010ade16681e3138e491c15b83e50ece1dcc3ba8a05249a280a15bc37d24ea49c213ac009005a003c0058011001a033c066802f0066071c4ad814503c604140ef82b7070609d40dc81bb071a15a430f86290b0216342c38537059a0f941d983ab0f8e1e6c50f9237155a286a3cdc3b3075627e455688168a6f02840ef89b9137e26dc3b687c5155a26ea1c6c0a3037606e408281df018e02641c685370ece1dcc3ba879b106626ac5098a1514160e6e2ba839a906726cc3ba8cbc8f8f27840868a188f370f3c6188c9b24fa484229bc2cd0706078c08283e507660eac92089f90a6e26ac50b89df14260cd48f88a0b0aea48dc50785d10be218c428a851b140e28442df8613110a221c444879b0f221e4c46e8867118247bc3e384908a6f0e0c0f182cd07ca0ecc1d283ab248227e44ea850f0bbe14dc40b8a1d143e286450d8575246d205e08689e10f8a279229bc38303c6175c0d280ef030d0e360dd80a1020a077c04c92690eb226e44de89b70ad60e343b3877313820e6e2e08536871b143c2ef89bb0f8a1db492089be84eb077c0638099102e3a944d9827512e226ac90b8cbd12ea25ec3b6850f059a0e0c0f183e50bbe0ecc4bb87170f8a27dc4b94275936625a4166838d0ece1dc43b987750eee25fc4be897b12f217ac1cd83350d7a47bc46e879b106622b41e286ef06ea196c13a8962871b0b341c181e307ca0e341d9897f0bd6270c920897b23e225cc2ba922d246e25dc2e8927aa46f1da42db926ca3e3148c00349c38706078c16683e5076625fc3b489b312ea47c438b89f712e61f144bb85d11386001a916c5eb0ed2145428d896f12f216fc35e861323de495c44249f79f8a0fcc4fb51f1859a19fc3958259042e1c6a40bc1df013249a440b8ea58c3e16042c6858712ea25ec4b9876d0f8a25dc556c52b13870e0c0f181730349205e287875912ea485c4bd876d137a25cc3e289770bbe0f3c40b8aad12c526f61c181e30bae267e68d81a48bbf078c91642b7801200b4007800b0022003406780cd005e00cc0e3895b028a073408281df0132177c0dc81bb0146267c4de85690c5216042c685871386275493a82cd03c60adc4f18a1d065e0b841e089f306c64a1a15bc2cd03c604344f489e10eda0cdc8f887c507ca3aa44f285bf056e27724eaca0d13663a924dec2cd020a27544de9217135626cc0f1923713c60b844f9837d074a32f41f25237821a27a48f89237197b1dc438b8cbca46f078c1f283b3074a27b43c189d8a45b174494051f1866e1db41b191f0937b0b340f189b313be0cbc916921714261db417089f106fa0f943b989bd142948b61d282e113e1275608289cb1356270e4e7810d138a26ce1d589d49357143c2fc84150ace11743239236933f02840f1810503be026493489ab0a1e267c2b486170c3e18a42c0858d0b0e26e44df89b70eda0cdc3e28ea9137617042df89c1136611c464b84af095a02343548007040e26be0b99054933f143c05081bb037204140ef8099242e26fc3b683370eb226e408689ad135e267c3b989c1137b0dc48f8499f83c6267c31849af8ba2175c4dd87c5136d267e2b783370eda17fc4e18783135e4a4416982db133e26f41b683c5106620d441b879b0f221e4c46e8815118247bc13c87c78dc61c823c1c3370eda4a4a3acc50f0bf210542b3926308ba13dc32387710eee1b622efc009005a003c008800d019e03340178033038e256c0a2809912ce177c14a82cd24d627544b48759245a25ea3acc95b03c6071c01780cd03be00340078001066e0b843ac896b016a0df43d583e50f061dcc3e3897d02220dc42b783c093ab0b3410a82bd04b2191491b4759866e1db40f182e112d60df41f287710ee61ddc4bf897d12f20e6c1b886bd13aa1d6290bc7752481177e4b381e3020a077c93492170bbe187c2c0858d0b0e49844ba897b12e625f43b687c5071625dc0d28173000d177e4b3924f0a1e078c931897524aa49044bd876d0bbd4956931897512ce25a4920897b0eda0b844b59255252f0df494ac1e3034a05c60b88006a51f14ec4b745df8bbe495431845df866e1db42ef85ff12fe) (q (ReplayFast.packedGroup 6 0x2f040de8baf0cba19bc316862307ba1bac5d984b700ce36cc3488b5b010e02344998a7f12f20cec19b880d16751bae34783e91ac506f633787710eee2f043b98bc5037a2ecc3478db2837b1dc43bb8bc10dd62cec0de802d0ee62f1431483e307ba1f64348896316b5260604580068fb319bc6d946eb8cde36cc0de802d0cde1dc43bb8bc10ee62f1431686290c461a443ec8b5b11ba24cc37584b708be019c046865b14fe25e42a18bbc92b71dcc3b88bc506ee17243bb8bc10a160b240ef877517861d9c1f1895a92f31dcc3b88bc506ee17243bb8bc10a160b240ef877517861d9c1f1857512b71c8c45f88c10f221e4c3f287b31112066c06a8613029e06d404c80cf15c11bae3b8877717821dcc5e2869116b61f640de802d0eea2f0c3b386290c460f8c1ee83d707ce0fcc5de85750b821bac32d8723117e1e44438853d029a27b407a89788dd71dc43bb8bc1037a00b4316862907c20f7422e82590cae08846d386e3055a36e20decc290ee21ddc5e0877517861bac32f8b3b009a24cc02789ed0096263c4c186a90ee21ddc5e0850b0eea2f0c2be81dd0c460f8c1eb806701b21ec43d987b50f221e4c3ca87e50fa620e4445813f037a267c53f41bd820a1dcc3b88bc50ece186c1f183cf0b920ddc309819b078a06f40a781d115c11bae3ec86eb130225fa3ecc7710eea2f0c31483e307ba0cf44c7895a8dd730a43b8877517862ef42ba8773178a1d9c39188c10f261ecc3bb8bc10dd61a3c5d9869116b619bc316862313061f6425b84571b4d1f6603380871266077c3ec46eb8cde1dc43ba8bc30eee2f043b38c231b42113c22b89830dd622c43c988c1131e26245de85750e4526561f789919082212a4c7c33b067a2cec02789ec931319bc6118da108ae25fa375c66f0ee21ddc5e087670c5a188c30d86f10dd6140c27e850b0d762ecc5dc8933096e036c27b4983858e0b2459d804d1265260633787710eee2f043b98bc507e62ecc3478c2308ae36824bfc6290c46150a3ecc50b01b119be3ec866f0c6e369a4bec2c90a161bc24bdc3710e8525e653f808d035125ce1bb85c90e461d0c4b4c8bf0f07234c468466f8eee1dcc35886b30fb21a343b8877517862f045e287670c460f8c1eb866f16760cec16389690e4622fc46087910f26234445886f10c16142c3a1893306ee021c3c149698eee1dcc35887710eea2f0c31486230aea15e45de9265175d258e46e8933006e256e0a689ec91bb18b41f183e1010e03a2433c80103e1211e8eb821090671ffc40bc883108d19be3b8866f0eee1dcc35983dd101a1dc43ba8bc3175e15e43bb87730d621acc3ec868d178a1d9c1b883370e4622fc3c888d10e86172453f808d0d5119be40b866f0c69205e3ec8da6901b48bc5c147d98ee21dd45e187730eee2f0432f8b3b07ba2034359922f236e1dc43ec480d8ee20f741eb863f05fe1f663ac8b828f8f1e643ec47c587ae0f74180479d87ba0f5c17f47599a620bd465c46a998a61dc431183e307ae1aa43ac8783835229fa3acc7590ee218a41f183dd07ae03ac180814919722e0c07989ec8eb3342c0c58cb88d531dc431183e307ba0f5c65c81a914fe001c3548d31060e0bd45c146a98ee218a41f183dd234e00845de814d01ea27b22dac3d7079e1dec1b0456980c611aa29dc64d0dad14de32784248783200c1cdc8cb0f3901f6002862307c60f5c0c0807d03510e363b98771065b1ccc2d7877a856f20348e9841084eb157c21241cd8eee1dcc35841c78ee217fc31841a78cf61cb20a5c14b06d60d9c52c414b94a60dd454841458a2a4a12067c3cf0c36074a018c033005e00c406680cf03be02640068011001e00b400481cd038e256c0f18145065a0f740a581a712c2262c05081b90376028c4c1898f251a143c13a89910a6e15a430b861f0b0216344c98999021a1f144c38995067e3aa42df898d08e2325c257808d03fe26bc00342758a1e0f740f185d70b0e18c42ff85f9133a264c0868987068a0cfc4cc89850f060e6c4c441a782960f4419681df018e02641a38341069e09d43ac81b90376028c1c689db13fa271c501810d140249c40b882b713fe15d41e0836d06e2268c502853b0bba069a15bc5f907ba078c2eb857f034e143431841a787a2078c15b81a6871b0d3c1a0834707ba0cb4082838d0b6a1aa440b87c7139e28742ba83c106da26a41b2825d13e5205e2c089aa8d530d3c1a08347065a272c4ef8a13141615d417083c113e20db412e89a48b6b078c2a2810d0f8e277c4f485751d52143c3b685b50b8216fc40b89eb13ba17cc2388c9709ea12bc25686d5011a1aa438b8007040e05cc830438d86820d1c1e881050b0e20cc43389ab13c6273c170838d13e5219e1a0834707a2272c4ef82e1071a27c2419c5870bae0d3c1a0834707ba0f440f1810d13be27144f4850f0c6217fc4f68783071a27623acc34f06820d1c196896712d225ec170921f073625cc2ba83c106da09744b1439b87a20e362eb9294856f097404942758682052c082809912ca26b49218275014204344d889b90b021d6213ac14b12ca490c1a089ad069e0d1c1ee83d1065a077c4b6896712f61db4170921f04ea25cc2ba83c106da258c15b858112ea1f1475489770b7e05d494742b78a1e498c2ef89750f8a25da13ac5d7252d052e0f18105069a) (ReplayFast.packedGroup 6 0xf841f1879901d2252431483dd029a303401c8a20837b1dc43bb862d07c20f8c3cc80e91292234443887e50ee62fdc1bb85c903b61dd45fa87670c4615d43a1868d037a237429e806f07ce12dc0b641bd8eee1dc431483e307ba03d40de456f8ee21ddc31683e107c61e6407489490c520f746038039037b0534510419b93321dc43bb862d07c20f8c3cc80e91292047c3c887e50ee62fdc1bb85c903b625fc1f9804d00de066c620814f0ef6316208fc7710eee047c090c7c51749047e41a87f10fa21dcc3b8877717ee0ddc0ed87990eea2fd43b3862d07c60f8419b88bf1442256c303856f0af22fc45f08ce5023e048458b81bd07320f140e1809901ca25244cf87770ee218a41ee83bb058a032c5a881c3009e2c5c08f920c933f1dc43bb877517ea256c2bc8be10ade2fc430387d1117e288419b88350fe21dcc5fb837703b61e643b38c35023e048458b81bd07320f140e182c5019a2d440278c0692b71dc43bb877517ea0cdc3b38e9c917f0cdc0ed857d01e604f23ccc7730ee21ddc5fb877517ea1f145d2895b0f32288419e857d00ce1d9c38f88bf0f221f944d18aab1a36267a4d1c1dd0b9203cc46e499f8c460f8c1eb81a4902322d4408481583ba20524cec55d06491f4e46187d2933720dc1e2498f985204cc65c495b8ee21ddc3cc8a210c52188c1ee83d7004a009c2a1830717de2e045d2487783ba050406c882f8fa6230c3d947978f2e21da3ccc943131e046e08287770ee21dd45fa8767022e256c08d811901d62c5c5558bf1037a1c5c2b783350732343c0a98bd90e3e16d446483150f3220ba4c7c989000d20b646f882c931318a41f183dd003e05324adc62307c60f5c4a180eb0349250e1f183dd0c5205223ebc88f0fad23761bb819c91a7028c30980d50f2a222a460c7ef110920ce30987b58fa6230c44447958f2a1ed23f7c8df0fdd20ae46a88298f2621cc29c4815828222cc0ce47b18eee1dcc3b887b117ee1a4c5b147b18eee1dc43d848098eee1dd4344877117ea28845a88be10cc600f460f47b99a0235523d8c68f0d2a2d823acc36104cd01363b8804d07ba0f5c17f87591721141e17d83ec86eb115c202437187e20bee41981ee82e30aac10e416d8ee223743bb8be50ee62fa41eb83e1009a0a4c5af86911a4e0f740b68cac82df1e643dc416d85fa0bd45c8404d91ba1dc43ba8be70ee62fa43bb8be5131e00940268b470cbe05b45af82030d2218ec6d0416d8506263a026c98f00ce07a43b8877517ce1dcc5f4877717ca1d9c0268bdb0a0e19740b68b5f03ee369c4c4868082db0b0c348837504f21bc44048814809b263c03381e90ee21dcc5f4877717ca05bc016804d1286077c164850b01b21ec43c8881502da2e440f98b5f0d220dd413c416d8ee205bc0278a09009a05b44a1416f931e009403381e90eea1dc45f3877317d218a41f183dd02de250c0b88a9b012e17241bb81f317220cdc17d80f313350bee0ed882a82e3263c46e87710ee62fa43bb8be50106256a0b7c8dd0ee21dcc5f4877717ca05bc0f9895a82df1dc431483e307ba2e444cd816d8eea1dc45f383370ee62fa41b8877717ca0b240ef898f004a1d9c31183e307ae15f417d80f3153606940b6879111a205bc1e288370f26230438f416f8ee21dcc5f4876702e22bfc0b78be30b761cfa0b8c7710726234a0b6c7750ee22f9c19b877317d20dc43bb8be50592077c3b38835078a05c40038bcb02da0e4c57f42fb8eea1dc45f3857d066e1dcc5f483710eee2f9428582c903be263c03381e90ece186c1f183cf05f620a43c887b10fa220d406a813d078a026408281b903aa2bfa4c7c1e911ba1dd43b88be70ee62fa43bb8be50c5a18a431183e307c20f741eb898f0cb6197432f8bdb168e26744a181df133e07cc5c8837103522a6c4d1845d04b2053432b8a09232203cc65886e31959268e19b802d009e28242be80f302820bec92487d0933f1dc43bb8be511ba1dcc5f4895b92b62d7a4cec62d07c60f8402680e8865b1dcc3b8832d1b99266e0a68a08933318ec3bb87750c960904341498f9b4e1dd43bb863b13121a0c1208bb49313191c6e2498385661b6246ec8dd0ee61ddc35b87710eea2f9c5f2828518a61dcc3bb86b704d234c40e680150c6e18f46d38d6d0cba197c4b1c3ed126720cc0f648dd8ee61ddc14586b691a705c45e548b38fca234c3e848578f2a22ca345c01f05251a2634586330d11204e45a88568fb30f841ee825304b21c8e01080068d531aa421e41bd8ee21ddc5e08773178a06f45ad86910fb11bae0f483068d530f9c2a1466f8f32204a0dec7710eea2f0c35489ed067a1ddc5e081bd175e19742bc85070cde1dcc5e287670c5a188c6d987230d1e23145d9879510ae237421e86eb07ce12da46ec7710d5227b40de8baf005a00e446e89328d5319bc4b186a90c52188c1f183dd0a8605248ee897981da001a4b1c7710eee2f043378773178a2d6c4adc6911b65203612682028dd7019c3b8877717821dd45e181bd175e19742bc85070ece0cf439188c10f261bac0ee87b314fe020c49982c901b11bae03387710eee2f043ba8bc3037a2ebc32e85790ee62f143b3897312b61a3c499808717651aa63b8877717821dd45e181bd175e1974375880d004e1aa2406c7871b4d1bae3b98771178a1dd45e18bbd0eee)))) (q (q (ReplayFast.packedGroup 6 0x279403e89c31412282e3238dcc94130e346d74a078c8a19346d589bd0f2527ae4f58d50940b08b410849eb93d2011414d838d1b8127a6326832c93bb1dcc3b885ab0e65276600e83f093871ddc3ba8b1b16ea197c5b9404d809a2de432f8b2093770f8c30d83cf03a603ac0ea47938eea1e4a451c7770eea276238bcd39098e352203ec71700fa35ea3c9c9dd13da2c7c32e8b188e2f13142638d7480fb13046c640458e2e195464087710ee6011439987170cae19441f1862d07c20aac131807d000e16ac4dd89eb0182008414180e880fb1c5c15580450ee21dcc39a835f0e660f8c30d83cf0b5603b44dd81d10189011638b86550cae1944316861b07ba0f5c1e78c8505561e4c1318267000e0d840228325038a270c05e807d09dd011600386550cae1944314861b043201140fa856713d227aa3c9c71707ae0f3c155826701de0d823bdc07f05251c5e3b987710e2e194c50287170ca6373238bc7730ee21c5c39a873306be164c3bd8c6919ea281c32686470b5635046a48d3906aa18cc3bb87730c5a186c2778d3d097e0194237885d10c2233445388a30fbe05ac0d580c5052a097436286b30f25281e3b88773140b1cd41af877b1aa927f620986c513ef229442749eb8c661ddc3b983e30c5a188c30d83e107ae13bc060807f01d20a4c01184af0d6126268e68212914b22ec4524851a32a210a3a1c0c7017d1c5e6428dcd1b0e191c3ba877110a203bc3ec89bd0e861c5c2b0898893bb1ddc3ba89ea931335646d789f713b91d0e077864d0c5a186c388874313d20714277898890a31dd43b883d7079e0d84133829510a21c5c184874301da001c295800913fa35646898c5900ba280e109878980061e2440549fd8c52188c5bd854290a3191c32687110ac2370442889f71ab127e600a81ec93ef0c44676485187ae0f3c1b08d590a8a099c14a82131016220c4288413082212e425f84271b5e36744ee847b0a4e1f624f9c18b126527c60bd80c4808b0f8c31683e1038a049c0038045017927b632f866116e127ae5bb8b1d0cc62dba03ec5ad00f927a62d6852e93cb16b423d49e388262786001884d119a1df24c4c3e30c5a0f840948007017e01164c4804501d127763bb877513ba2efc5d5865f175927763bb8775166e2ce432e8b2e93b32d245a5865d168127563bb877516ea2dcc32e8b6c9387071406249c1919a228a4dfc545082526f6316862908b2472c22e49278d7a249c0518aca937718b430d86510cae13ba4dcc309042526de21683ec9367028c0528ac88d7f1ddc3b88b09160a1afc56349af882e10124d6ca23126d26ae0d680b5000646fc3d549a983b603d419c8140934b0e1c0d4499f85aa03924ccc6c508d6218c454498f8bea1d924bfc5150b9a18c2377c76f0ddd25e628e80e48353078c0d4496986ee1d021bac0230c720dd24adc63d080925262c085f90a1e18c2460c6131182070a4a1c1db06e601b40ce4933800647540b247b5867a15f430987b502790ade15b821091bb100c203863d096523461558266917f24cc1f7433b867608e2438c653235520d624e8090902b03d42e188148f6f223c3db48098592142c06a448d8b7212323f5c2ab01891f962af81288f8b008c22284048f63223c3f5479d884a107c324845e8f33111402b47938dc635120e6c1cd15522a4c0b08a42839b073457a815517ad1e461f984b68ecf03b48cb4579a3ce1bc20e6c15b02a62c520ccc44500a501361eb87990c460f8c3b88777009a06a45554121839a0a4a026c7710eee0f841e783d707ba01340828121246a263c510416d8e860862090c7710eee00b43b38bef0af228843b98bf70b920ddc0b6877517ea15f419e819901e604820ccc1db033115e60268105128505b602681050eee1dc4314861b07c60f741e7814f03a22c5c0aa8bf302da15e23b3c04d020a1dcc3b8877717ee0ddc2e4877517ea1d9c31483e307ba15d439f88d50f2621cc29c80f50af106660a088b303311d0e1ee83cf064219541924579829228820b6c7710eee0f3c30d804d020a0f8c0e8816d162d15be1bb85c90e7e25a438f41bd8b560d820b6c1090a422fc208fc63b0237191c31a404d8ee61dc43bb8bf70b92047c3c8816d0ece23443a1804d023e1e443cc87770ee218b431184b70af2046c8f081bd0ade2fbc1f98be082371dcc3b8877717ee047c3c887e50f3230d40b683dd07ae046c51082fd13462e922bcc5790ee21ddc3cc83d707c205b41498b610c5a01341f1806d04e6252466480e501d24784131826501d60aac2da8d168af31dc43bb816d023e1e44468877317ee17243b38578809b05b43cc87770ee20f841eb804d0f3a0a4c5b087b100e631323cec16d023e1e4446887730ee21ddc5fb85c90ece1d0e346857992f61e745d2416d82da00842bc800701da03bc644818b198115e60b680210f3225e461a453d8c8210220cdc641080d05b63bb8771023e1e440de8bef0c5a0f841f1879901d2252446887e50ee62fdc1bb85c90ece18a41ee87430d1a05b40a68a2101e62e9429e819b08be0fcc026806f0f62301c0f9803716a114f63b8877707c60f74314814d144203cc5d2862d07c21e64074894917c220242b781f300da2d820b6c7710eee18b41f083e30f3203a44a4877317ee17240ed862311ba01bc0b684b707e62f843b887770c5a) (ReplayFast.packedGroup 6 0x1ce43a783c70e9928463fb88a6941f00142044a0b92f60fb2504c00d07ad281e28886fa93e30f2c1ec832493d71b8c33449e98302078c0cf863093bb109421184b9084e46b423549d58046111420349c3887e10824dec64908861082453c229114d26ee01187869357143420249958c9226524d4c00f0f1526963fa83c4933f164c23749958886108a4c7c5830e5125f631c863492f72104001497980261e2a4b9c73d0d2d25a6219841092cb0c244a3c223043d251611f81fe926f13048d9846a924f044c8f183d6922b071405e48df8c82222a466c51901cd232e25384089187120c00883ec9177144445d488f911e108245dc2db1cd522d611a88a7801e07b2451c309044122762a284b908491b8614a86e10db52256064800b0f021e9c03c4893911a2392448c64100521022447c4b908d5222e0148206911311ac213847d0809221e3be919908212216243846a91071304209487d8dda21ee42b87da8adf1dac2b747b583ba1ed2439c76b12e520562bb881490df2594921486983b6480242cc57713511e660118798907f1dac4b447758eda25ea0d3c775034d1c863b68720832b076c0ca419783b6065a0cec1db03391d5e3b487568ea71da43a947558ed21d52069c1df01a51c7e3b6871e81b3077c06c40d583be0352378c76f0de105060ee8140827b077409e413b83ba04ea09fc1dd027d1cfe3b5873e8e831dac3a046ed8ede1bb240ec83f10391fb641f87ec9063223c42c47f5911e1fd23c6c8310f191f3641887cc8f8720c43e147e191061f823e5c8830f951f0644187c08f47220c3d14855916a21ba426c8b510d1206645a8818907b230c43d483b918621ca41cc8c310a920de46f887c8fbf229c3ef47bf914e1efa41ac8bb11391e9e45d87a6901f233444a479f919a1e7a404c8cb1125184e44886128fb7222c30947d99112184a3e4c8870c251ee64428612878b20ec1e2477990720f12001c77900051e363c680028efb1df400141bf83b206fa0e0c1d90381035e0ef80d6838707640e14089811226923b8c771131d1eb60f3899e8f57079c4bc4793804e20d20cdc02903351e160ef88088eef1dbc4be41458b0e05123b9c51524ed1d9601287c88ec70d1c91740e983ce03a2073c1e701cd06960f181a481cb079c07241a383c6068a0d0c1e3034107560f081d483a307840e846fd8eee1bf237dc7770df51be63bb86f88def1ddc37b47618ede46320a6c1e50299051e0f28146829307940a4474f8ee61d3a396c7750e591d363b887648e571dd439547298eea1ca2393c7750e4d073e0f081ce83a707840e9474b8ee21d8a3a4c7710ec11afe3b9874c8cc71dcc3a5462d8ee61d22314c237078a20dc311c8c3101d186e1e2861324f220f227cc3c5107e20f2279c64f09da10921f1c0db01250f7627c861909e50f3e263816d80c226aa090c5430a5501f68cc87f8808b35fc6e287750ee2011438985610a8a04843b983e30c5a186c1e78dc902da1ccc5b4835506be164c2d581d109de1fac03e83dd08262134466885d18fa3644031846e80fb33746828d8d00ca31e403e81ad082605ac42688cd0fb516d64f8847a87c30a2c13243dd80fa12fc63943d78f0a000a1c6c2ab04410dc64ca840e865b00741f7416d8ee61dc439a4121808a4644090804523220cb46aa4121808a2da2067c8830f59013600e8370808b033c1ee8657009a0f84324825904a6008400380ef0ca60f3c02280990c9e16d2067c61b0c5a011404c86290ca213dc02682170c9618cc31183e107ba0f5c1318267019e03bc4f2800703ea096c011801f095e0482067c61b0c5a011404c86290ca213dc02682170eee1dd41f183d7079e033c1c6836113ba01f435f80070cc605b44ea87ab0f251afe30d862d008a0264314865109ee013410b865501da1afc6de4629808a02641e783e10c520af413387b90fb20d7c50547d9879e1ee4323804501320f8431485b5857a099c2da8d548f73011404c83cf07c218a415e826704c601341ee825303ea354468d85b48c53193431489dd1b9918a6326864511461ee43148045065a34e42608d3c8f730134022809913761f62314c3e1009a0f7412982590042001c1e783dd06460f8c314861b01da1ee42b3814915ba277c5db810919d1228e322804d008a0264316861b07ae0f3c27886d313ba099c1b080ef0fb11afe1f18099019e1afc68781ad19d11eae3d580a1126e19744a247ab960a197457b4793960e02844a3416d87c618b41f080e7003e0392026c04d0c9619540b68daa871b192c32a8daa82db013432b861b0c5a011404c865109ee19540b682951b0636f4263838d084e198c20780ed01de213c6748d0f117606b403087ab01691c5e24e847682db013438b866301da05b238bc3e3008a026402686570c3618b432884f7071a01f44f280cf08ee1ddc131879323b602940568915121a198448246638cae192c4de404d808a02641e783e1009a0af43268d55008a02641e783e1009a27a415e438d8eee228c1c686630cbe2f721c6c7770eea2fb43308bde809b011404c87770eea1dc41f18263071a193c32486531aaa36ac6de829b0f26105c4e184c51b3211dc4f291db019e249c026438d808a0264316861b13d60e346aa864d0c8e13dc38b89c31a810e364f58267008a0264316861b071a16d40778a0709ee)) (q (ReplayFast.packedGroup 6 0x1cc43a4528787660ea413352858b1a16240cd5239875648e2940c0290c8249a293fc37f04c914f629e8476a4fb1b5c93dc6df05a239aa93cc9490bf2066c2bf83e48a7b00a4320853d08f22ed42c385f30b96143c1f2527788ee11ec210842523a717c48e952758dc61a6a35cc2850c7e1ae2931c025050630c492f9263040d49c61bc8304a4d70a54131526984ca098c101820724c20de4934526386f2498a934c3a524c70b3418241a98bb606a2930c207068e080a92fc283004a30c41a38206a4ab11dc35984950df9493e010823f248d493632882b9044149262e983e4a48f080c1c08204a487159409552418482192c10f523d8502099291dcc0d047e48de319821e896b143427a44b1896a1884258523585021d940128383040d25160108944a45f1d94012809703fe146411f80e6a45b1c5438d85830e59487e2ff874aa42f10bc1f65211848e0862906c133008548062fc852ea3e30aac3289197a32e23428f3c5ab0a5d4786133837b04c5477614f82db0439476e1568262a3ab194436f4d178e62345a3b8c70f0ee1474e2c0897ea39b131423751bf895e1ad28dbc3450e5946ce14491ad86b209920bac28b07c202541be8175034946ae24c844107c9469e32b8267232f087413183a306823a728c8c2671d3a098a8c6c5fd03a91ea623787a901693aa615682669d4b180430186de9d3b0b4c1bd83049b9b090432586869b9348e410c4dc584f6098a6e0ccc5181e36ce0f381e51b6536f6679818b192536ce0108db29b73062c6054db3847e01426d7c1e703c236ae15580bc9a0b194c6824da78b5a0602508c229041e28444014da183ce078405e4a0d83c207948cc919508260844085810d12c125d60f381e103ca283447c80a312e9367635986b5070a17643314d998a221b3416886fc9b2310b4334840f23b2225a6c6c6570841361e35985178a2e1bf26c1c2ad0ca208826bfc51b0ded35ee2fe81ce8f9b045420987cd10a535d62bf8d6d8bf20f926b1c64d0eb61c4a45dc6d90dbe22ec10e4d598b5611e20bdc3a70bee05ec0e8477b85aa1dea45fc01d117d35561888bd89aa3036c00f83e3012235261c381a49a8b03a416782628e0f0d14521872d0e0e48c26a0c7091485349e3488d269a7b03b42b0852a9a730d3c90b4d318efe09da19bc3370e3d349e16186ec9a2f17ec1d7870f0e91344e133826306f60b541494d0f893611da2c8c59106a20532685c591029134162b28424916722cc09e4b298b221cb2522c985165203d45224d018c76080267ac2ad17c533b613183a504c933a62e685d30a59339604b809105aa039a44ed1d124a202d444e811496930c6410f4045808a2d22565c045159527a602289e8955301145544a17808a285a4bfc04512fd252602289488c63011493f45df808a177a1f2c0450c610c1602283e486070c141e8830299bb1bf437b82d104ff09fc1314cd788fa335625c8476999331f45894a71973a275c07a8a70998305545484cbd803a0bee17d83ee9973138423d4cb184d2098a656c5ef074249b264dc3a123dd257651c810712b92556516810912a9325e54b8afd02a62f2255fc0ef0b5e060255dca27157e056c55d4c9181b6014a644c35f04c92d4e347869116a532163ca87e89903007c68d4c7d97aa054c5534c799136216a1f1c01f07c531ce00e83ec98d3196c3214c59819e02d2629c5ad08f131360308a0a8cef014433b8052988313048d88568986b15142064c31850600941014c29911a0e7c47287569847008411f8056981b00846064c1f8456083a606c23f0405258e00e896290e30a2c25740459b8a21c40224c07a3ae083a5fbc78f11312cde1118b3697972f2c3764bf5844601525f9c1ad01692fc611191ba97df0c9410f4bed845608425f4c29b041d2f9e030878a97cb1fdc8dd4be38516098a5f0c12303a12f7e3c187c897bb0d7c133489580b622525edc3e7003a2aaa5ecc78904212f5e005878a9797215c4714bc5847e08725e1c4a308ed2f0621683ed132326442074bbf8c7e18d25dec3770b9223643a04bb98b9616ca5dac02908092ece16886fa975f0ec40e9404f809e0d340a64bad8b0e15fc20e4bab8b5e03bc2964ba593c2103a5c8c2cf01d1228e14a88a2970712fc2354b81884e108a5bcccd719aa0f925bbc783247d2dd624183f108da2dc629885930a592dbe184821e96db15145b4c5310a552d8e322863496c314c42944b5f8b5e03bc2974b5b8a2239aa5a8c3d70fbe059a5a5c1d101892d261c082cb07c92d1e32784209687145c7354b418c4a18bc0f181e7095a024259dc58b02912ce616b86fa966f0bac1024b1d8c962c72590c433081d2c7e2888420963b090410e4b198872230a58bc34704b12c560128006961311ac34986c4960f18cc2104aff8c92108257ac01f000d2b861cb82189377115c4dd4acb8abe09d4211850f084614bc2258a16955b1e04505885f111d2aae5558011001a3e72555ce19003637ba554c52d0a56153450b4a9b89ae270a549d1a303d929fe39d873306fe1d3a52cc5b707e1290e1a2872891131304444432b8a5a14a40028545080e109c208432786560f2419348899112103a510c73d0ea21cca50fc53112f725ec1f8488f884e223a50ec593143715142974a0f941e14b250cc25300a1285e2ce85a50c61285600c8fae9427) (q (ReplayFast.packedGroup 6 0x7c6058009193206541148b45044608d4651864b043a078448681e511e6041c4978151032e1f8c3f782fb18b60ae43b889410bde0e840e042fb800a078c0f08c5103ce0274486890102a2322c0bf801f18160f541ed802507be0f349258009125232640ca822f03ca23cc09b862500c606e464f886906be1f9c35f893e832b079c0f0890d03ca23cc083892f07aa0f6c1ef83cd2496246c4ac8251042a02f449180a718b5027e0f381e1121a0794479812912760424643409d98a2007c0128929000a00241ed83d507be0f341898c0b1932492c30680371362027c30585bd0b860bec45f836f058202744ac809b02a203546428194813b302c01b83d507b60f7c1e6924b19320784559809d15f5027e0028c51004a007c189860d1362302c01b83d507b60f7c1e6924b1252326400481e103c627fc04f818115f6322c0ac895893ff00146288025003e0c4c30689b1181600dc4948c9907aa0f6c1ef83cd249600240f081e3013e06044ac8151191526c6605803707b607840f183df03ca28c45258251136208540938a75020e321a4d8c1e303c228c40f380bd25a2297a04fcc51003e0c4c605860d006e0f541ed802507be0f3492589291932001400481e113622acc04ec25112b2079c0f0809d013e27be6d58c5a813f079c0f081e300c2018c04f8c8b193e2bdc4ff817e813b079c0f080bd158a027462d49b199320f541ed83df079a492c0f381e103c618bc31289590136054462d8c8b032e02fc05e817f0fd220644d8896304d20dcc160809508e212b434682769363079c0f1847d04ba02524acc1e703c6000c50587f708fa299c0f6460d98a20c4c4948c9903ca078c4ac81e112da18340a8815313de26c400481e704ba0254969c47d141526c60f281e112da079c05e89b125a3028462d47e783ce189425181748c1b07940f1895907aa31441ed802507be0f34189924b003e302c49480090fce170c30647e783ca07844b68c9907b60f541ef83cd07de210c420879f0006010c04d822918b636bc5a2460d862607940f18959032e1fa43ca87e710761f8c3f78c8b03c225b400280090a72181c30692d103820eec06a52d183c2078c0c085ad193e164c0f2896d0136028c8e049ff84ba11c404a49c786ee1cfa189c3131252314401281e503c625643158625138e03f42a189fe96cb0e6c00149c787b60f540f28307138d2b3e00187f703ce078c50581f108fa299e13480948627314400f8929000a07840f28313182e04cc01b8ccd0252049c1848a670a8a305c0998ccd1a6a0adc2af8d5a94cf07940f08127063e35ba189c00518a2009400f8b65001207840f292d1006e299c07a80f307de210c8ca8313181e049c18492d325aa2b3c1098c14862731440028025003e2d9453380f300124b4401b8313182a4b4c567c1e703c22b3c6d58c08959f0f6c0f083d5159d0c4e533800518a2009400f8b6501e6002407a83ef109220040f883731086465496882c5006e0ce41ed81e107aa4b4c96a8313159f026c17e8ace86272fe40eb80d30f6e0f141898212a5ab079c0f08295013a02f46044a67800a3144012801f14cd4b4e0f381e30f1a000c50588490fee11f41f7809501f209a40f852d196ca4b2c533c1e316ca0f6c1ea82fd05ea299a5b2c3db03ce07840f183df03ca304c0998037198a049c5b28a311496094410a80bd25a6297a5b2c1e503c2304c0998cc5024e00dc1ed81e707be03cc9688b25159e094410a80bd16ca4b4e0508c64a5a30f6c1ea82fca59f21043fb83ef01f207ba966c0f305d14b2e07a80f305f5262e0f081e51566041c4c552c98a8624e2597c1e703ca2cbc4ed8037125d24a600283db03ce07840f183df03ca00a40118027185e301449489011462256409980371866292c0938251042a02f49668a5e9253008c0138c051252088c96449298046009c6028c2f005200141ed81e703c20f541ef81e5259604cc0798c33024e0bf44948acf164a094410a80bd16ca4b360508c2ca597009c01492cca593009c01492c925964b3661783cd07be0f6c1ea8c3d03ca0bf417a89c6a59730bc1ed81e707aa03cc01b82fd12514b2661783db07aa07944c580f305fa2c92963c439085a3062962c347067e087a961c0250522081a960c44f08411eb602880570a3a1eb295fcee9035a3e2a488c911020e23e295ec63716c54aee26089e296ff131c5bf52b98592142c377482f867a15f409f882f01ad4ade050839d03854ad623f84810fb14ace1a082cd042a0962958c60303a94abe90483a703a6156c2fb852ea55b161c2bf8422a5571c6c38a85530e590a3e30a862109e90a36146828f060949e62708476963f105493c8bb50ba6066a37fc6ff163e39aa954c6571b1a10942c0845ea54f195431a52a589ce11da951c7c310914a862ee81a48def144437b529f847e008431d864b163a08146069237843e0eac19f804498b3316445447ab80421eac1a48343246e0812611c28304c91eae02887ab18454a7622f8422a4770ed430181d2928b251419f923a9177194445d5271853e0974938529b84ca099c140827b25330aa418252978c9609041a2821ea4e30904131826524823404154833f24e14a3e141928ea52b14446cc826304f60a147355293850a18fc35a5291868a0c12947c26304ca33b4931528d85060a1425b528b8bea) (ReplayFast.packedGroup 6 0x18741e69302a60b0f54312874ea6071ce43a548938c5e0f7c36586fa8bd71cf40a9883d03ce078448981d703c60f54317862507be4c0c15f82c915922c3c37d93010d761b343658afb1606073439d85090bd61afc8f792ed11254c0e39e815303ae20f41b484f911b60f54312874f0e7a0da40a981e125da1cfc58953018c5e0f7c33e8e6aa5ff00e42848aa782822a960c580d8907b07843b7876d161e4bac588473d83c60f54312873d0e9e2a9a306c037058a18340a04755805a117239ec1e103c628ec1c9897706d620f4552833d0afa1d5439e8738a5fb497439047558ed6078c0f3890303c2075c31792fd0cb61c8445e88c924ae13e416082bf0592295c5308aa316721b2c35d875503994bf66da876b03c6079c48181d70c5e0f7c7358dad15460b2432f869109f2293452b88c9066e1d8c536483d8e7a25dc31583db107a1cdc3968db503c6079c48181e125fa2a8c3478691192e295c8ef8c2b007200dc54a867f1499477e0f3862f0c4a0794345867f08ae477c028468b83ce0f541ef81e500b2014c126868aa5fb078c0f3890303ca4bac33c8a4d25f7016401b8c2a907b1cf430e83cd107a4be639c8748907b1cf40f081e3147625dc0f287050e0629ec09681070e7233aa2a5c7d9107a152a97bc1e703c2242c1648aeea5eb07840f18af102aa2a3a660c1e103c63302979c1e703c2242c28584ff15de1b24573495783c2078c0f2895702aa25aa978c785031604f2977caa502a62c42976c1530b922c4a4bbc1e103c607944bb815312bd4bae31783df0cf639aa974c0d70f2a1de24d2c107066626940e14cc199822bca973c1e703c60f541ef8293004e0242972c49d004e1c5c23c92790c621012685c0ed000a092c325821f00ae1a1c1a18d0aa5c716ac6ac85290ba64b8695683e4a5bf006c07e83f0a5bb164c23d52db87661b4415e86550e994b661658292a5af17440d252d58ba2352294ecaf725394b462c5814ca593005400e8490a42f17f40e8434b86961cb26d0c2d501d1366e030878c9aeb126c23c4c858566099a603c53723a62d1a5ffc4d108f500c603184c508de284442e803123a202ca3d4c4c505361ea257bc4230a1e10922c2c5850b1614a2567c1ad021d2b1623c850d08f52ace011840294eb17342594a67888a108a52fc011242d284626291c093ff219423742af855e0a8418248cb804e232a3cec6170c321e724fcc26913df0d5413249b184ce1cec15782b30e9926362868ce90a5e35d429649718a7e1e1a3fec7bf0ff9256668785f308f12506323897c927f0d74943873a8d0b192422186390d0924f60028090927724ec02d8063188d24ee637805f185924e613989f8925f24bc02d8061186d24be616805d18c514ee3ad853a9253016448ec0530042094a480c651055a1b6a479c1e703ca007c02948bf83c207944b8810b160122ce317862512fa18d431b84b690d30a14131446783ce078405f4127824e119c02e8c508fe718ac0f3862f03ca014402c802308b11fc60f381e109c202fa0cbc42700a5049e0cb81270b56119c0308c8288cf049c2d681bf8b5634420cbc12703ce078c3b281e11b42119c14a82ab04d216ac0df81e703c61e4c033862b0c5e024493c801f08b602740cb8c171a32284469a4197800230ac2178d37032e34723f3d1d703d91f9611489628fc733e42178c1088cf079c0f081e3012a06fe23880be824f06fc0f081e308ce31bc030812688cf07840f1806500c6318c55f8c82837f079c0f081bf056602f20dfc61d03ce078431781bf09de02fa0dfc46703ce07840f180bd1b5e06fc02f80650fc630dc55f8c568fc70f6c0f381e103c618941ef81e50eca0254048817504d20974002801f004e05fc608825119ee33cc6778cff0452120c48e898d0072258a3b8c42f0139119e0f381e1017e12e405e829508fa187431785931b5e0acc27781bf0ee208bc0f381e300ca07846d780bf097211f42c9846710ba46543f18cf3157e355a3f1c1e703c202f414a8213041e1f8c0778311197d1f8e0f381e30eca001c00f83110f63303c1148cc48ee3017c61f822f1866119c42e919506270c4410941bf83c2078c0df8c4700ba049e0938cfa837f08bc1ed81e703c60f7c0f28765037e007c0288053089e094a17dc2f5130908be0f081e501da1f920e0d27304a506fe66881e703c61d9468f8d3b07b60f7c1e681e51836094411483210622327c0998986832f08a460381ec832b0c4469b4127957e366a04fcd3b1836229c68f409d8c56079c0f1862503ca24a404e890111e6027c07a92c8813f079c0f0809d121a079447981e31202314400f80251252001400483db07aa0f7c1e68c0b17fe3264925809f032e14840ca8939190e170c2bb812703820c4c11781bf191617bc0bf82fb128108be0f381e1121a079447981e31202075c0a88959159e0ce4117836f027a18363e9899a86271fc43f991eb0fa606741de813c85f71c3c94541c1876e0ee4459819c832f079c0f0890d03c624040c0893d02aa322a0cac3db18a20f541e683df004a492c00f8c0b001202744948c99032a08a45a2822f03ce078448681e511e604dc002809f17fe078c48081d70a4224e42e18197159e0dbc0ce87b1078a06e44f7419783c6079c04e890112523144002809f0a4224e42e183db07aa0f341ef80252496))))) (q (q (q (ReplayFast.packedGroup 6 0x207c35d8752903f078409681b712ae078c517808b25ea15f410685bd03ae1af40e685e515de22341ea86250e9e330439b8bbd0dc636fa35ec1b712ae022c97a857d067a08340f081e3025a28bc2de81d70d7a2234463871e8fdf00b412d91f708bd1e463e3816f154d1af60db81e1025a178c57388c10daa099a33fc1e1082a137c571865d1b11188e307874a8bdb1874317855d09dd0a7631783df0d921bea045c20d03c204b40db81e30bda022c14e85e10bca2bac38181cc841b078409683d50c4a1dac106408b83c204b40f181b712ae18ac1ed85770ae215ec5748aeb15c61c0c0e687910e5a0cec97b81e115de1c0c2f681e7121618741ea862f07be079432d867f156200dc19c80d90f661edc31188b704721bbc0f486bb0d7a2b9c20a84ef04ca1cec23c82931856022c028479183c2079c48581e3145e18bc312806700de1e44572433b8c5e0f7c19d45ed83c2079c485862f07be142c2848aef15c60cee33c8e6a853b06dc0f081e3025a28bc2de81d7111a23640db81e103c604b451785bd03c2078c51783d50c4a271c106c74f15e504b61ea86250e9e08340f381e3036e055447f829d151a142c0f0812d039a1da42f3895703ae330439b85bb1b6a36fc348868f0dc6294c5418dad06764bd419e857d111a231c390433b83ce078c47f91df185600e401b8a810cfe2922106c1e703c606dc0aa88ff053a2a3428582c903c204b40e68769041a179c4ab862b07b6075c1ea86250d7647bc47188e510ae1bbc32d873b0d7e33042dd888d0afa1cb497a429d83c2078c09681cd041a079c0db815511fe179c4ab862f07be079437d8e6b0d76196c98291ef0e6e238492e829d25ea4bac33c92fb14910a7619e857d0e4104b60f381e3036e055447f81e10c5e0f7c0968a8d0df6224c3648a5d01860284641875b18fd04b610681e3036e05544ab862b07b607840f2833b11820a7497a87050e0629cc096810719d61d6c394429d8d76079c0f1815511fe2974050850b05921dbc0af85e712ae075c2be85ed111a1ee4309881f116e1fbc0b7829d0dde4adc06b865f020e08440178788918318741e688c0867708340db861d079a0cec460c74b0fab0f54312860f8e9e1ce219dc1e703c6055447f850b0ede179c4ab81d70d761b5454280a30bda0cec97a87050e0629cc54481070ae2230219dc57d067517b60f183d50c4a16ec3a78a908677079c0f188ff0a160b243b7862b03ae18bc44687b90c2622dc436816f0dde133c06b865b0cba102c016845d150108360f381e3036e055447f815f12ae07841dd83a1036606bc1ce8399039a297453988930e0a2a3497a850b105e00dc017878b1492202c9828215041a4c1c6ab875b25f106de0f081e306762bb40db8bd10bda0e841ce81cd11262daa2f6c1e306762a2c0f08aed0c5e0f7c0db8bd10df64c1463e83770b921aec0f289f50c1e2f4c2be833d0faa079c49a81d70bda07342f791ef11ca239c44684f909fe0afc5e686cd16d517b631783df0df6079c49a81e115da075c44986c916d62f3415f85ed09fe186a41ec5ef193506de0f2833b13ea183c5e987d503c62a2c0f3893503c22bb40eb83d50c4a1ed441e413d836e142c164861b078a063c0c987b70fae1e140d6813c836f0b240db47b5859215f419e83770f6a06de0db81b503620f143db87d725e11ed61bb85c90a160b242be833d0c36184c0d981af02de1e140c587b48c1f1f5419d81e513ea078c54581e7126a0784576862b03ae0f54312860f06720ccc59e8ba725d61c145e881cd0a161d3c69c8c7d178e17242bd8cac8fab0cec0f08aed03c60f54312876b1079183e19d8aa51366183c0f289f503c62a2c0f3893503c22bb431583db03ae0f5431283df078a48fc4cd87b70e7a1e0c3118bc70faa2cf401b874f0e5a31f432d86790b9220fc11c8bd103d2142c34880d916ba019c14947d586762a944d9860f0fa92a960f08aed03c60e841cc81cd0e0a2e9a4d9c1e306762a2c0f08aed07aa18941bb883d8e9e31f23eac1e513ea078c54581e7126a18ac0eb83c50e7a34e45e3473d8fae1edc2bd92fe8c1f079c49a82c505922cf49758bd08677079c0f081d703c625dc39e815306d2244c19d86070c1e15c42bd857d161a2bec58886eb0e0607343ea881109f20b141648ab926022c3a408c62b03c20ce469c8ab88fab239c3ab47038c560f6c38187288dd707840f1838f072a2b7c2f5c70503990cee0f0873d02a6079c489836912ee0f6c0eb81e307aa17ac55c8037058a0ce441e81cd13662c3c3b7850b0c1a0e3c56f87051622197c3ea887701b203cc3d98ad50c461bac19d47d586720b1401b81e103c60f541ef806700da062c55d814105261f540f488110675183619c82c5006e0f1430687b7154926ce0f381e11226075c31783df0df61b244498b0301862b2427f89b307222ff4974483d92ee0ce40f381e102a6244c162803706d2075c31783df0ed20e5430684f9078a062c47387b701b2182428591ef161e1aec37d45eb83c21cf40a981e7122625dc0eb81e307aa189441e85eb07720ccc19e8adf16224bac587850b0e0a07349848709161a17a43ab88e5111a1d3c97653098c56290a382c62b0e0a290a2f5c73d02a607840f185eb071e0e5456f81cd260a2c4c98492f98c3a0f3497c530983c21c142b78b10a60f) (ReplayFast.packedGroup 6 0x2bf4037848e831b075c09e8369247e064427c88db0ef21e540f381e10306054c489808b0d1a078c0c680d50c0a01b40378abb192e1abc0c9c7410fc506460f381e1030604f40a9891306d2022c34681e30a0a142c64b881f0d4e2aec0368d30831b1de430d87950326035209ec1e513ea1c1c3b1857d0eda0ef40c681e7126a0784576818303ae06445e882c90a1604f40d981af073a0e644178b6b0e5600b401b8039167a2f1c93992b2832307845768183011618740f1862f07be0f340c883a1073a07345b586cb0dfa17263a683778c8e48c20c8c1e513ea1c1c3b1857d0eda0ef40c681e7126a022c34681d703c618bc1ef87210cb61bf40c884f906ee236c5ae806d18a2025435187e30b921d020c8c1e513ea1c1c3b1857d0eda06340f3893503c22bb40c1808b0d1a075c0f182c1057e2d745b581910d4e1b2c3f18bc9039a17243a085050bde2f7a390c76d0d1a21cc3908bd511921a9427c82c116b91c1e1de818d03ce24d40f289f50306022c346862b07b6075c5528c030e5a196c2bc8bd1034e19e459e8059006e309a1dec1e513ea0cf43b183330e56022c315870686ef06443f185c903ce24d40f08aed01161a3430e862f06ee2f443538bc90a0a01bc1de8795109a035424780990142028c2308b6b179a1b3427a43bd83ce24d404581910fc60ddc5e886a7179201bc0f289f507b60f543f489a306022e121bbc5c90ed606340f3893503ca27d40f08aed0306022c346862b07b6075c0f187b50a161d8c3968aa50cb61ddc45b88b910ae1edc27c87ef06662cf43958d390e0a2f1c0e6857b0bde1f6a0c8c18d03ce24d40f289f501161a943578bd1179201bc2e381910fd206741b780f317090dbe1ed83d5060106460f389350a160b24045868d0c3a18bc3ca884d10ae1e1424786ed0132131423086bb09ea2f320c6c18301160ef41df837303220dbc0c6837716ba2e145ea86a517a2224c0f389350a1607944fa808b0d1a18ac06c88770f6e15f445b87630de2196c1a5489396ba2e140f3893503ca27d41ed83df005a00dc01c8b3d178e07cc939825a8af30b24285857890fb078c0f389031516060c04582c10592295c352881e90f7142c43d8776903f07840f18aa302a62c3a3f7c037067203640c884f88ec7060c3b18bd28fc7060c0f081e319911f661ca87568fab0a54130476383c2078c977472b830607840f18ba715b2055453940c3852a030a377c64512f9060e0f081e30306341a35fc55d0a5d1a46273847a862b041c1998314881b0b2437643378592142c43e420d894611e20dbccf70c5618bc3f1812d88b60272045c1e303c2060c683862b07b6079c0f081d703c60f5431281e5036e022c0b0815b129623ec0968a3d0ede0b24285820d0faa1aec19b81cd0e760e5435f91ef1482238c92b85bb10ae1ee4377857d0cb61cb451f43378faa1aec10681e3036e022c0b081e703c2056c47d812d147a142c3b781d707aa18943118337257222dc206888c866f06dc045816102b6188c3ea820d03c6079c0f088fb025a28f4285876f02c618ac1ed81d707aa189432d872b0eb61afc6da8a410b761a443ec8abb24ba1cb451f865f066e28943b18a2a8e57196c40f81e303c207944a5862b07b60f54312872b147e0cf432e865f146228943f78893081b16ec20648938c461aec0f181e703c223ec28582c90ede07944a581d707aa18943ec87db0fa61e5442b814101b21bb400987810f4e1034693868f00f51fbe31583db0c5e0f7c3f7481f83c6079c0f088fb0c9a1b443678a29018628d40528c7e8fab1f5410681e3036e022c0b081e703c2056c47d812d147a142c3b781e5129618ac1ed83d50c4a1d3c4608a410e7207342dd8db51b7e0e5437187531b5a15f43238729147d1f5610681e3036e022c0b081e703c2056c47d812d147a142c3b781e512960f54312874f148216ec46081cd0e6e0e546da8dbf0dc636b43a9857b0afa28c451f86730c691d4e0eb926c8d7b495c3ab462383c607840f2894b0ae215f451c8703147d08360db81e303c218741ea8625079a17940e6862303c606dc045815b02c207841ea8625041a0dac206c74f1481083604581b702c2056c0f081e30bca07342f18a350daa28a41c886bb03ca252c2f08a390e0628fc19e860703ce23ec0968a3d0a160b243b781630c56075c31791e9078a196c32e87b70fae28c420a845d0faa00b46c280d90282103400989e0825b06dc045815b02c207840f1862f07be1bec09685e50bc607343648a34825b06dc045816102b6083409681e103c64c14520836b0b761dac0eb888d11b21cfa106c1e103ca078c4a5857b0afa28c419d8a3e825b022c0f081b702c2056c0f1862f07be1bec9828a4106d61dac35d81e711f607944a581d70c1213fc2848a3514620a74366833b039a28a451f8395057e0cf492d408b836e079c0f081d703c60f54317862507be255c0968a2f1216083404592f5067a1af4304850b09fe2bbc57386fb053a1b343a786bb039a2b0c660839f057e0ddc92d46bd836e255c04592f50afa0cf410681e103c604b451785bd03ce242c0eb862f07be1af40e685e5111a184c472816f0f8e1d4c37d86bb23de0eec97f879115c600dc9808ab08ea706dc4ab808b25ea15f40eb81e103c604b451785bd041a1af40e685e5111a231c472833d0e42)) (q (ReplayFast.packedGroup 6 0x8e400a83d70f021efc3d3815f0c461f640e6415f802a1f5c19c888d028216e42db8b3103d601ea069c18301a206441ed862b0e5a196c045868d01a634e40da81e703c2075c0f1895711fe28bc5468a8102be179c3b782c90a161ddc2bd8039116e1edc418888d01b210f42dc85b7002e25ea0dac3db0c560344396865b0306022c34681e703c2075c0f181e502c6058447d894b147a28c43b782c90a161ddc2bd8039116e215c3db883101b210f400b878d1092064c3ed85b914b1064e068818303c2078c2f285e1039a1c0c51c419183c2078c97a8161147d035631583db0e51034e31583db03c6034c0d38a8e81a703440c1862b07b607840f18161034e28fa068c1830c560f6c0f381e301a62a2c48180d5058a0b24526881f01a2069c3b140d18116034c06a818303c62a2c0f389030592207c06882c114ae1a841628a4d057e29841e181e1147607944af83db079a15f40c8813f020a041c0848a7b1542085419487110c69064606980d510fa1f8c0f181e712060b0452b808b03062a2c164881f0d4e2a5c2e283bf0d1a1f443c18740827b06b40da8833027d03460f181e712060b1452682bf14c20b0452b81e512be0f6c31783df005a00e406880cd152a19f412d82590dfa0a4415c8c2c81ab022c0f180d301aa04f404c81e11476079c48180a114c2028c54e8191031b187431783df0daa4b6c27a81538f3611e209ec1e503c6034c4af81e7120604f401b8a4d00722a54016808b0c560f6c31783df24e6051622e825904b6195c5df413d8c560f6c0a2818d03c6079c0698903027a078451d81e512be0f6c1e6882f020a041c1928a7a828b078c0f380d3120604f406b87af24ae1edc54581e114760e4c0f2895f030605143b1882f020e04240d88a7b15421d5c38781cc828b03540f180d31516078451d83930116075c0a28193078a0d9c52b86ab02a606420c9c1e301a62a2c0c1808b03c21dbc3b4881f039a1a7c0a9c7010c6905160f281e301a6257c1998a7b0e0a064206ac13d03c6034c545818303c228ec0ae839303ce240c3f181530c0a17142e08c97153e03540e68737028a064c06b86bd0f5d064e0f281e312be079c4818039005e2a5450583f31ae106363948762828b035439b81e103c6060c0698a3b03ce240c30e862f013206b40518ceb153a051411784f6828b034c0f181e11476079c48180a3153a0284530818301aa073409e8a8b01161a3435d86cd107a2f2c40f40d583c607840698a3b03ce240c06a8a9d028a028453086d5260d051606981e301aa2a743f181530b822a7c0f081830b8a325c3028a8b06d61dac09e8a3b072607944af81e71206075c4d28a7b0e0a1d8c19e8779078a1e543fa80d7038600b401c8109152a2a8420a814481ab078c06987e302a6170454f81e10306171464b860515160dac3b5813d14760e4c0f2895f03ce240c0eb80a3134a29ec3828763067a1de43ca885501ae0354016803900ce2a543b9814508c2102c26541538fc6078c0698a8b06d61dac0f08a3b072607944af818301161a340eb8741119e236c92b84f906660cf453d87630e0a07342f78756827b078c0698a8b03c228ec1c981e512be079c481818301161a3431581d70c22182c282850b192e207c35386a30fc6052c3a088db09f20ce4199833d149a29ec3b1867b236d034e0c1808b0d1a079c0f0813d12ee054c4898193073a06341dc83910dd61d8c2be83690fc64bb441f88d511ae236c3e98795077a05043c8813f031603c427f816d01a50ef60c1813d02a607840f3891312ee064c1ce818d0772022c346836925da1f8c41f88d90e7a2bec46b885707222b241c78adf005a00dc55c92b30cb619f43bb881e86d3060c09e897702a6064c1ce818d0dd61d8c2be81e103c60e540e6839115920e3c56f81e712260da4045868d0c3a075c31783bd103e142c2b88abb0d5e1aac57e806f0b8e183445b87b710d6223406a848f098602642308b030daa13d2306c1e703c2244c285861d079a1034303c6bb0e9a1c3431a45718a1601b413b881b0efe1edc45780d90de200b401b865b25662ae21dec61d0c5e0f7c1e6869f0d961bf408d874c873b079c0f08183027a054c489808b03c61dbc3b5881f16261a8c3528afd012a01bc5fd419383ce07840c1813d02a6244c045861d03c60f3416082bf05922aec564881f0d4a064c13cc6cb2605064e0f381e1030604f40a989130592207c04581e305822aec3538afd00de1a9439b83e118ad06360f08183027a054c1b4897703ae078c0c686070ae215f42bd8b0d0ec62bec381881123da07320c6c1e1030604f40a9897701161a340f1818d06660cf456f87630e0a07340c887e325da20fc46792570eae17a45868709261106461ea8625031f1cec331418d83ce07840c1813d02a6244c1b4897701161a3431581d703c618bc3bc84f9247e0f1440c884d10ae236c8f587d70e7a2bec0c8860d031a064c30d92ed0b8e063c2e18c9702822c2c351802d07e6207c22f865b0af1064e0c1813d02a6078457d836901161a34302839d0dda207c0c981e703c2060c09e815312260da44bb808b0d1a078c35286a315762bf403682791286124496492ca873b181404c81e1030604f40a981e71226022c346861d03c618bc1e686bb09922c0c27a84f708c2105420b8b0d0bd207343a587390f36) (q (ReplayFast.packedGroup 6 0x1aac51e82c9066e21ec09d861b0d76196c51283650e9a28ac0f986350caa094a0a5c367058213e20a2c0d30306034406a815b03c207940f1816112960cf42be81e711f61db4045868d03ae0dac3a084f911b20b24160888d147a2aec28286a7146504f6069818301a203540ad81e103ca078c0b0894b067a15f40f388fb0eda022c34681d70bca0e5409e8a410b760dac3a088d911b6223427c85050a160b045198a3d0d4e2aea09ec0d5072a03442f280d30306056c0f081e503c605844a5833d03ce23ec3b6808b03ae04f42dc8a330d461abc51e8abb05920d9c8f6413d8116060c06880d502b6058406b83950bca034c0f081e503c6252c2be876d0ea5035e0f181e703c223ec282850b14661a8c51e40d583ce078c068818301aa055447f8957027a16e42db8a8701ae00dc0a28a4881af022c0c180d1027a16ec66080d502aa078c2dc8a8307aa189433185b7150e079c47f814b151a034c34680d7013202840518a5d150a063439d414583c62a0c0f388ff007205149398a8081af079c0f188ff0a160b24315862501ae1edc45b87770cba150c1f98a80828b079c0f188ff0c5618bc0168039244a2a0209ec1e703c603440c180d502aa23fc0a58a8d0a160b242f380d312ae0cf42be876d01161a3431583db03ae18bc1ef818f10f6184c524865b0cba05bc540813d005a051209ec13d01ad052e0f180d1030603540aa85e701a6255c2be876d01161a340eb8191032629240af86130fb622340b7884d11b2069c529816302962a0a0d3c19103c61a341ed83d50d4a33043ba928314c9058e0f381e311fe18ac31782c100e20364248802d00720f9c540867d08bd052e0c8868d03c61a9c351814b0e8233020afc0d1030603540aa81e3032629240f388ff01a6255c19e876d0116078428284ff0a122a0c5428a810d4e19f4529815f058207341d081628327022c0c180d101a6255c19e857d0eda05540f181e711fe075c4ab85e70322063c2828a830d463304353814b006e0b1434681630e8206bc46a87d3027d06460f185bb0b7233043518a82831f00dc162813d0c2605bc06b416383ce078c47f868d03ae182c2828a830d4e1a8c0a58cc109f2236c3a040d581a6060c0688957067a022c31581e703c2078c312890b145e0354558803702c6063c282850b15ca2bbc35386a315761cdc1b9806d18ae2054254854315d1058e0f080d51562079c48580d301a2060c045861d079a058c282850b25e62b94577874b0d461ce20b1c95703c2079c4858037058a078c51785bd067a15f43b6868d0c3a075c1e687911172184c2f18ae702762bbc0af86c90b9104ee32f877681ab07840f3890b0306022c0f1862f07be035497b82c1057e2aec56186a715ca14140c7813b0d961bf206ac0d103c2078c51785bd03ce242c069818312ae0cf42be876d01161a340eb80d5039a17940b18ae30322063c282850b09fe2b945778ae70d4e1a8c6cc8abb19822b0c1b98741073e2dda0c7c18301a207840f181cd0bca28bc2de80d312ae15f43b6808b0d1a075c1ea8625111a236441f818f198106460f081e71216075c32d867d0321058e01c85090f22184a06ac0d103c2078c51785bd03ce242c069818312ae0cf42be876d01161a340eb80d502c6196c09d819190f62bba0b1c1e103c628bc0f3890b0c56075c31783df02c62bbc37e815f0d764bcc3658ae70f72184c561886d02de1f1c3c880a5099e4bfc016840b08ba2b8a0b1c68d0c3a0f6c0eb83df079a142c19b86130d761e443a6802d04b2096c0a9c655177d03560f0818301a2255c069808b0d1a18741e686090b2e178c2f08ae715d603540af8aef02c61d343a585ed0e16054c39c416383c2078c51781e712160cf42be862b0c5e1aec33f840d116e22e439e87910eaa2b8a0afc62f07be1b2437e40d583c21824346865b01aa1bc4577813b8cda48c206ac65b12ae0cf42be92fd1161034e068818301161a3431583db03ce07840eb81e303ca034c0aa85bd02b6242c4b58af1027634e439681a715c6196c06a8aef25ee15ec3b78777116e1cf444683330bca17ac395413b81a2060c069815503c2056c558818301a2034c0ad81e503c205544b581e7121600dc1628af101161a3431583db0e521cb432380d502760364033806f11662b9209dc1e103ce242c1ed862b0e5a035432d81e512d600dc16286250f661edc3e98839116e21643788ae915de19e4571857b0d510356285850915de19e457140d381a2060c045868d0c560f6c0f381e30322035439680d302be255c47f813b02c6142c2848a8d0cf22a020b1c1e703c623fc5248037058a058c06b413b83ce078c47f8a49006e0b1419c81e1145e0f6c315872d0cb61a340eb83d5013206b405181b3150a064c546876f0eee15e445b88b90fae19bc09d823903d20be41838a648327191c30e81e70c5e079433c86f300b213dc60785650845058e0f381e311fe292401b82c503c228bc2f383db0c561cb432d81d70c4a07943d987b702de20e445b86f1151a19e402c8a8117f215ec21e861307ce16dc2a18a8682bf0f6c31580d10e5a196c0c181e703c2078c0f2816111f6252c0c98a25006e057c51e867900b2309a0afc1e103ca078c0c180d102c2252c0f388fb006e0b1419c816301161a340eb876f0a161ddc45688b71172495c3db866f01b2) (ReplayFast.packedGroup 6 0x36c00284790fae35423fdd1430c6e45223fac7830c2a186430b8d5105820fd422c863709590b0606d800505811fbe217840e8e7b1cf430081d1074e02ec13342c1858205860b080548e7b036c05e82b30fd21cf46a847e98c2a18842774149829201423f1c42d1322052a3ecc42f06e104f6362813d183d1f5e2e880908fa7036c3c185f7017d1f46265869a8f73003c00c8df28f6f1a6c33081ec8f6b18cc3ad927b0a751ebe37186c30ea21eba3d9c019086608d490647af88f21ccc23e89728f5709a406380928f3b127425186428f370acc13147799b5e1de23c2c3f1108621144e088350f091e4623d84790972139c23e90bd0dc61e163618a210d2d1e0e06d91a9017e1dfe1d881d08ef30aac2e4458f844627aa046c1a5011a163a042c1a5010a163e2e88478829348ac0a4858f00a9176e04780930bb606923bac27d04c91dce2f98bb88bcf07cc125821d043e06442f347638c660bfe38382fe8eab08ac1148de48ea70e741f284d108ed1d062418aac8e7b1434256472b89ba0e72390c08f119a025a0bac4a302ea2f0a388c439046a32f2366c1e303ce023a1c0c38307021b341e983830702039c04747098afe150a0bac5f319ea05d431084f685ff4b1417f470787021c161bc82648e0320d43fd46f380fa103a2e2c6330b891bb62c98527237212e490546eb885e282a122c3cb07b209145f746d184ca1b4435284ad012d1b4613286a50d9b025c28c808e8d9718cc2f282ad07260884133849787460c121cec49707391b2626e85570f391af6125821e8d57125c23b85130122352404945c78a4e11ec56285c68d53149c2a78479094219e233ec6330cf91a961be81a48cf71cbc33d467f8d6e025c1bf92a08cfb1534956852a8cf70dfc331467988f62b146b646238c460c12336c6150c2e150a32fc6210c4e150a32ec75b0e65188e18c8247043d184631986d70d3e1cca306cb7d159a04244e2460b8bee073a304cf171e3a12fc78a46058c0a2b4c08389ce8c0b043408589668beb14ac2fa852e86a3135c37a83508bcf10542f386048c0f0bd477c4605882a1a2428886cd0df517d62e585428bdb153422581c28bd709a443343b387661d2a2f3c2d10d11179615691e082eb17cc67a81750bbf144c27b45d7877215e22e4c63304ce098c10e8221049248e474e45c78bf213da2e2c75b0e2916f64a381ee8b77103422781f30496134410e821f1766064434445b98496015a2bec4df08f6301c23b457b8452010a2bcc3990b5611ec56285ff09ed15562258555084515c62e585d308f1142e2ef8ce489ff01943c644fb885a1042267c263052a083a265c26924d5130e2d58d590923263423d448f8b960f92246c63310922e041f7443da3ea0edc9488d62881b113c21143c380ca221a1dfc131124d0ef61aa83bb852a099a1dcc75b07310ede14391ac873b12841f243998b56356410684a114fd0e5623e842714150e4e13e82a304c50e460318888871f0a0c91743738ca64aaa1b5c06325750da63248aca86cb08fc3d543518c9e1b6a1a6c01d259d0d263208b1e867b0e949314337887e46aa199c063126d0c561cc83148653126c4ac43078552372217ccda11a890b268d3920e858b0a7c6e242c1803e324212bc4fb0919095612b83d904a90afe229897084f347c492642398c763732117c2ad23a9034e1d480d283e7192496041eb8c7e4b0a0e6c3b52561070e32b8422836b36cc94f41a78b1a34e20c9c351165106462c18d40831f0ea4945404f8b1e013a0c6c641176902262eb80888307004421c83ee82c7087c110823d04764a620b0c34d0291057e28980e482ab120c00d8bc0829710b46394145855a3dba09ec8a5100d04ee2e7866281ab0d2418040d38e6217d43a540d1a4621d3a045c61d03c2078c1e6808b0d1a060c06880d502b6058409e81cd01a6181430485e3146a04ec520836b0e82235c42b930303c6079c0f088fb0d761b242068a3c827707840f18183027a073406880d502c2056c04580d30bc628d42f08a39027618d43558264827718741e680d78d9e1c2c3a640d383c2078c0c1813d039a034c06880d502b607940b0894b0afa079c47d876d01161a3430e81d7079a04ec1db838f072228b4514814501ae29043a088d9111a142c13c8a3c81af022c069876d0306034406a815b02c207840f281e3129615f409d83b7027a07341c78a2d072228a40a280d7103a0eec0f388fb0d1a18740eb83cd029628cc0aa8abb0d4a1aac51e8607066d0556038827682971abc132414583c2078c2dd85b9148228cc0a286d10f35051630e83cd0e9a1c343cd413b83c2078c0c1813d039a034c06880d502b607940b0894b067a15f40f388fb0eda022c346862b0c3a075c31783cd027622e40a28abb06ce0b0406b860b0b7616e42db8a41146628dc3518a3d0af21bb432d865d0d7628c43a683f30f36194c22c40d791b61a340f081d703c6184c3a080d7148105160f181e703c223ec0eb81450c2614142858a330d4e28f20a2c1e103c6051209dc0d30306034406a815b03c207940f1816112960cf40f388fb0eda022c0eb814b157604ec0a2c5bb0b7229043578a328277060c0f181e101a203540b081d701a61db40ad81e711f607944a5833d02962aec09e81cd0afa022c346861d07b60f7c1e681451482035c3ed88570d4a)))) (q (q (ReplayFast.packedGroup 6 0x250e3ad82ad117522e611b866f1171240e24589b691ff3aac41ac82f1cc51f0e7da882f1df11c0602e878a8d57016c3c54455855a1794131821d05a60a4a046c08d0c8218e431e849d0d561c0404c80ef08aa02123cec2950f851c06205879d0e011f0e902840e8eb310b48ec88170d4b103c66b89b68ba311ec1dcc295097205b2046c08d077207fc141826319da17440778c230d4a250c3ac8765018e0a547a180ed01de1f0a3ecc31110451f0e83a901f21e201843e143b9811a0ee42ebcfc3003242fa2c2c92700c206b425c8781234211ec3ee82690b2609941aa816a877303bc42286430cb60234076840b0772175c2c2882f0fa321cc7e190bf21e238cc3bcc311045215e6423893487730ee404685791f850ee60469133077244d2046c08d050617440778c230d4a098c67681ff12861d643b280c7052a102c3bc80010036175c07680ef1f6a3e5c7c387c3835a0c4405791fb042507fe14182630ba203bc61186a50eca0b3c676863b000a20bc06d80b908f616ac1b083d10e0e09640ff47798ef20a0c131840b0566175a3bcc283000a17440778c230d4a025c23e8263052a33b431d809912861d6407680ef0ef21f0c188903b11fe3ff23e1c0ef0426202c40b8be7136e240a3bcc0ef220e23fc835408d81de21140468642879f131c08bc29b02d902364b88947011a11f418180ef108a03b42058117079e15e42c2877921b6402c86f8e21062210bc3e8477981da18cc17a877906120c44670904d1c161aa438c842f045219cc33a8b248ef30bd423e80ef108a1de42d583b724261ce41aa88210996208a3bcc8351ca9172641a8e148af303bc076840b013215e487382f5214a461c4a2904e879f045c4a3808d08fa03bc076840b000a0f3c17a85c90bae161441790191c5210bc0998a5f108621243cf87c3100200fc07f81f1018e0624134808e8b9303bc07683cf081602642bc85c8879f34b482f900b21620f3c86f45c9800a0bd48528061234209a4366918722260f3c8274117928e03bc2058cb51fda3fbc35485790b56045c23d85291bfa12e429887d8879f102c3bc85c90bae0a541e74957803a006c7cd494792e2251c4ac826901da03bc3ac896b12ae0d54133829512ee2634109831105c2402c4af8ffc931b202c4018be70fee471482f49779f2e3e1c4b9cbe70622202c1094971803a006c7d4495781de251c13489590eb225ac076895712e20bd441091a1062201847fe4971a1ca0ee4873482185ea07c441082e892d742c48358fb5003a258e17a895f80c246824acc40b0bae1c0427382b3010e03023acc0ef0d961d641dc8dc2928f03bc07680050d9a1b2c131829508160acc2eb85d104ca1a9404780c7128e0d544ab801b12b20c4482683b9209d2566411821305ea202c5f3905e92af3fb41dc8fee928f42c48359019003a01840d6877d23a202ba4a2c4c7124d250e3b282cf0506001415e8721071e251438383008b1f001418882131046200c17588090b1e07fa422c0050c6e128c5e1867f85160f845f18d990cfd20d652f82291092200449a47918b561e423d7c5ab08f612e43d747d194be210c3e89199232a103c36082128fa3210c4229195106a177e3e88212811b102c23c84770e0202342d180990bbd249e0308926926f06b4582493580320bd40f74927a342132c0b6481b885e206a489c2951311242e063805492070e4c67e9093212a1aa42d5893f087923fe21688e780c2366c505885308fa335420748e592f612e4470c53113c6236e2a2852891b310b4429884911af103c66b814a8eb31b2c15685e5079a1d6246ac4c713c523367a188c1905e43c22e8c005094211e42e8809682b7056c08147318c66139c64282b308f61cc436f48b78f1622ba458d1290c6e4492457c22b0ffe202c456c1ed0996307a449c31117d91b2e31986cb055a2226110834104392046408847a90fb1d44363487b8c82449243bc30906221af48784873a03e18e481d483d897220f2435cfc30c723f82433c28304c52166188910690ab01845d240eb9f0e03ac7cb483f8632088241ed1d124a202d44518114907318cc93e483382620402418c22b13d520be6d7881f8c660aac8cb838c903b09a4267481b9322297a40ac42d1c39204664282b302f603123d5c21d04420d0412d47018bae11dc25c8479000a16143d58811102a206c0768525011a031c05c8701084e10cc20191248e03003c319840f10960e6c3fb8041007e1c041118235043a3ecc0999014903718e46ac9134902b356487347ab88ee12e43d5801d102210bc207884b07361fdc3808477097210bc207884b073618cc04680c70172010401f8223043a3ed409980ed203120466ac8e548f57388421784770972103c425839b00220234063803f1f5204cc076900a8e03001411488a70f56010234dc05300a2109c111896282e71c0434d4085800a11e423b808d0a26039c67283d302e602123fec265043e1f4e1aa830905d1023600287d3012602441c3808c8b0b03bc2c247d78ffa04023e9c00508f205cc04845858bae045e06d87d7022e1e7433b81e50fa611ec272858507391f4e23887d288ab1c5c24e84790be6001422a46ab800a4b9c36645d79ee6175c7ba44558b36149435583e508aa2aca08bc0db0fae1e7433b81e5022e050c05f84e5073919de00286768faf) (ReplayFast.packedGroup 6 0xc441868cdf19c6186a11bcd4b1a9e08dc33786128f9303ac2bd848300ca25ec3c68a0b10ca10ac214846b08da12f42ca853924de32dc65987c8906f0f9c32147619b36130443285688e6321945c1458f96624a8c1f8457b81d602342bd858f00363f6a2c7c08d0c764564216858f13363b3a2c7c08d0e6243fc31d9159085a0a0c611826306aa0a5407690350b1e0c448b0821305661d844054731811a18ec8ac882f12ee3d5c39891608af703ac0a7868d07ce02342bd84b121a63b3c24583031fb6273c0c582f514d115ee075814f0d1a0f9c04690d3003a03b481a8fdb05ea1e4487f83110d2e1e8c5f38f57027e15ec7204791811a20bc3ac876197ce3d5a3acc2f50c661ffc34b896512691cc66cd885316fd15ee2178155826615ea09fc08d08161cc2075c13f0c7603bc0758155090642443b08e9682ab03bc3ac40eb827e03bc3ac84830c76424421682831846310413183551e3e0a5441782b320d6427c25f858f02aa03aa3b0c05f0e7b005c18a413f827e1cf218ac42d141504fe18a80ef0eb204fc02f8e968eb302348434315862a1cf6077905e8b931d6c15986de862b0c54077808d210e018c046908709061a341f3840b01da3e5c78f882f20d61724398c73d0fe91a5e3ff882703e227e417445b794923c7a2ccd1d703e10c56077813f811a421c241801d0f1a000c432884911421fdc2358b8308da467463984bd0b6e1664215887f110220dc41d8857119e14e417a893523421d84138873f0d2d02363988315027e02343ac805d14691d6639880ef027e28da398c31501de02343c8863f0e623b6c02e90988e630c5452e806100ba1e4431d8001011a3b547318759113e22a477087310f5e3b7252ec7910c7603bc18a8001011a424474b842d1206210c8cc8a5d081d1e4618a813f011a1e4402e8ea28f2303bc09f905e862b023409f831514521e4252cca2f1d3d28a651a801314751e4618a813f0f2228ec0468a3501de28dc0c586410c7e44a40768a4114521e3445588a10ba23d0c89a87af0e6244b2526ca4d21b51e4618a813f0f22293631e90be8f2304fc86d8a4d14521e2c405831501da03bc09f808d000a29043c88a371d46062c2e88991062235541098223045a0a5471090e71a2635641fa80548f232934514878d1156228418a80ef027e023474f90550316174479387912185293618a813f147528a618a813f145218ec43d4a29862a04fc5148639217d28a609f90d6862b023418a80170d4b006c73d43158d4a0c5451c863f0c7628a400187a50f1a212407680ef000a424481d916b0316122c2e8807707da297c7b080c7084e391c4178055220e088c6aa4a398c763f82514c08d1da91a9609f808d0d4a20b600b8a2a8d4b0c5409f86a50f9f18dc86b46a5827e436c352878d1092122c1f68a5f084e000c3d280ed01de04fc002900b1f52388482f818b0ba201dc4c880c717ea3552352c13f011a3a8a2e8c1ad07ae24cc3ef835502ce099c2c985d0862b1e34216885310921a92189c6371da904fe07680ef14720c4c18a8a4d1ffa04fc7c3431581da03bc51c801506260c543ac88d90f1a017402d8eff115e28a218aca39002a0c4c07780ed1ffa01743c587ff14b104fe0c5805d05ea00543c583d723421ffc41388af0f7e09a449a8b3101fe099411a82330aee0d5409f82e912661f3c416831494f703b47344a39811a0c4c0768e8891b718040e8431394f6236c189863d002a196c0778a3905ea2a0402e85850f164684457826904e6098c7b482ab22152a0631e90a31a0e42946ac85ab0932124c1fe847b0a5229fc2a781c6947318f400a80ef1f2e3fbc02e8d590b561e2c3be847d07fa11ec29487ff113e466451c88cd897230d2189ca7b11b60c4c00a80ef20ea01743c588af1f860bd42c288cc94f7236c077808d14f526fe25c89be94f729ec00c8e7a94f739ec74b82f50b0a23fc539c8930456299640187f71269236e077831311b6293600a886b05ea293431c863d212245ac02e8a6184e64682526c015116209cc8d0805d20e9236e189808d1daa18e475b4313803a0c4c52691d9102e1e2c02e80ef11b64292526c313003a1ffc40580ef14b22364449878d00ba016c52682f503e201a43f18a5d897211ec2d590a494b3007452c805d0efa000c8cc884111b63fbc17a81f104e645d431b918094b303bc00e8a5305ea07c41398a57a12218dc84c4a5381de3e5a189c01d011a0c4c8ec88171dc2236e6ac85ab08fa11ec1f884b90a62236c2094313803a02343ff880b01de3a5c73d82f503e209a4046858504c623fc14a8312949b3b9c4178f8c949320bc8354a41a03e19048054a3f8eb61cea51dd2671f5128e600a8fe50f6e3f8251bd05f0c8241d251aceb70c823a8a3dbc2730f6d28be00a80131f391f9e11587e7183d21f643e871a9457006c7364a29905e3fd24fac48b00ba25ea4f0c05d0f19273e0d0837d138f0e1c132415f80a6015c16c815e92ef18cc4bb49c58c7e16c4644835f08f20a0490a49c19382005c0098fbe93833acc00d8e7888ab18cc22a49b385ae0a4a4d2d065105e3c4a2dacc850566139c2da49a39f3620bc774499b8916017450549919e5e20bc858498d85ae39aa43dc87b21ad25de156896b84c607dc10e495f9db618f475b495985ea39ea4a3cf0b105e4062485c4271215)) (q (ReplayFast.packedGroup 6 0x12fc37182b104ce1dd414a86f913321cec5e742b18c820234869868d1a5a025c86f84bf076e0194077800506ba0ac414a825d2442176c45480c701b6033c0598f2e8563190404690d321be12fc0778d2d020a102c319826304fa0c1441f90b105623cbc1ee9209035a0a6c56342b181de023420587f501b6236c05e40978c7218cc002875b05620e4c1ae843d0a4e29fc3998621094e1774735809704ba1b6216bc13f02de190487390e5011a434c07580ef146e019431c887b1a5a34bc695868d0c661e2c218880b21be1b2c3ad90b10622084c14a82630db21b7c16b8b5a8da304fc0b7864121ce439404690d301d603bc51b8065147618e443d83031a5a1a34205835505ca0b9c132826705960a543688a29001a388415890df0df212fc3718b9513321cee1ee87e908fa3542158c26704ca0b2c3ad82b10e76149c21e46d18c8202340b790d301d603bc51b80650f161e444058213132104fe075816f027e197e0768a40886312fc27f89e310ca15242a3846f0b2a10c209fc7db020a1a340b780eb011a001488f80ef146e01948999135107244b425f813f0b261674237886509fe1b44514413f8fb603ac046911f0c7644940b780ef146e01943468105226644d441c912d097e1b8c42685470a92151451d8d6b1ace102c294865f0cda13bc66e8beb0b2a10c427f800d145238cc09f8c231e86482449b44318dc6214c455840f24421b0c2188c28909b05bc07589e313fa28a414a88669073023420589770eb620e453f85271ac647d41a283210562491241cc63b0c6618543108839252a260c27847db82de03ac85f47d1909a1f6a3b6c0ed1ef50a5e0768f8082df1f4414b816f01d603bc51a876d003203b404690352032019445b47d1852e05bc077801904121d640768ffd17ce251a3b6c0ed10e5184e0768ff6852f2a3c0b7c0eb02de1db4309863d052e15ec539910a852f184c31e876d00320a5c0b780ef213201943d9c78b0eb1184e075816f0eda184c2bd8a7321e1184e104876d00320a5c3ac878b00ca03bc309476d82de1db431e8fe48edb03ac7e146678ede1db4333457b916218e431e916a852f0a5c0b780eb011a3f5c31e8fba866320bc63786cb1ea905be0b7833105ea0064346857b14e603bc00287d100ca1e2c3be91a10eb21e7c13482731d56444c3d98263235a38a414a85db0f22036c79b47d1803225923c8c4c102d9184e00c80eb20ca233c4d2457b80320bd4077857b0c722164848457b80320bd408281e901d618cc321907500ca1e2c3ac869710ee1f42198c16f052f03ac0468a9114e6006404680ef21fe1e44843416f8af62a5432d868d020a07a4046840b0c8603bc7cb8fef00ca2a7444988b71016005400791d9019e218c73d8dfd02de12e4260833082df37f473d80ef1f2e01946598cb7020a104c20791b90a8a15242a384270862164c2ca85290c2614fc0b782c1052e3be254eccb51f2e196c3468105011a102c3e18fb5013213040d686cb07ba2a747f44297835a02d4058829701b12a763718a97160a07363059209039a1cea54bc63323ba1be2365c6cb08a92a56075886a9523456431c911e90ff434c31f915c8f9f21fc31f87ce951f03b47c34a8da0be18ec8484a3994723ea2545d0d30c764562544d0430c6e40ea543c0ef01da3fea542c0ed20692a0e0ed81dd01fd2a068858637220d297e0778a5694bb05ac4fcc5930a5123fe0779086907703b47bf48378cb607a441b47c981de3e4a1e1c0ed1ef103ae1e180eb0c7e25c22e4c0ed1f0503ae1e1801b01d63f921e1c0eb0f9220ec21685c907861e0a414c0ed105218fc805482981da410a1e1c06507ce023427f83c31416214c4248545090a103c1f784c1097e14c429488290c7e3a8c79790df05662f8a414c0ef000a436c8c08edb0b3a1b4614186d08f0703bc3c1863f20bd1e0e07790988b931e0c3e489f900ca20ec2e488b701da251c41490188f071f244fc8065029e20ec21685c9020a13fc1e18a730f16000c5058853109215141cd8485081e0fbc3d984b9098214c4294875911fe444c7148f370b4a1e0a4fcc9f9149303bc51ac0ed1ff927e62e4883b14e61f240778965a0d620bc3ac88811e3d233e3ac888180c61e2a41dc83b0c7e18dc86b883b0c6e1f242e480eb05ea03bc0768a5720762166032878b0eb2216434b483b81d620ec43fc66f21b520ee3e485c901d60bd407780ed14ae01943c587590d2e442c18890428f93023441d863f21a61f242e4808d01de03b484390350f2229cc87f483b81d602348ae482997ce1d623e4c0eb011a08da337c63b22d5172607584bd085a15ec2e4863f097a3ea40778f9700ca13fc3c58853115e103c26087c28b9332ac65380ef01da3e547c1806509fe0f0c50588490a92151c24083ef10524ad22bdc08d1fb512f67f286371fc10c3687d882f1ea508de8ac863722b903ae075857b00ca120c0a7808d081608dc00b801b002225c451c842d18820c3425c80ed1cf637f4198c7f51df10c368d8846a846f03ac2bd806509061d8411b863b0c661e345058865085a45d42358b8322de3d848b984b90b9108de3e480eb0af6120c3b080650c6625ec3c6878b141614cc29a8865085a10bc214846b170612e425e80ed046e439479790e70b92437a11bc7ff05ea1d6434b893503e20cc4138826d046e) (q (ReplayFast.packedGroup 6 0xc4400e81e907ce18cc1188a9d1fb60bd434b87a30c8645942ae8423081a109c0aa8e4084633d5c0edcc7b1ee606747ba407986220074319878b115e1a5c17a84bd00f23be454e87411fb501e625e8ab100f106c6188801d03621e2c032805d003a0c440d88817011a44f46be91531d8a45446ac85ab0d5211f4294853107e106c6046869702830bd47e84085810a08cc4088141029e0074082863303622a047da865b05ea3cdc54e894721fe019423f88371a9a38a488891130aba1f242a98af707ca337450b87450a5214c42e9848d0bd61ada0d8c085046620440a0814f105e06c4032805d1eae076c4228e6283b731dc7b5819d1ed906c60a0801d0f661f0a081cf690c6e3d82042c23310220214081801d0c6623fc87f4103810a0414119881102821f0c17a868d029e00740f483e70eb220bc22a87c1102e218c0ed8a97036210dc118826d0dc604d43b18ad70f160194638810284db20bc1f381e90d1a115400e8759102e218c198919d0dda14c4294855d1ee1076e0ed8f5700ca26a20d8c01d1ea246743768f630a6210d2042c23310220504042815d953a319c79c819d1e750216408823302821f0c34681e907ce10ec02e8489010a190a09ac1e1244e0aa4164410385ea0074541815d02a206bc0d880ff020604d408385351042223413682710789021654e86330bda31ec73185bb0e56216404244898afa137c093847a887700743ac8a9d0d1a07a41f389a903b6190a21ac55d0a5108c621a848918e5076e31985e71bd106762ae8480828310ec030801d0f1618cc0a082f50eb216148d0892704d212e40ce87b68283018400e80030fee1df40d68633097a05047ed819d04d207b411187ed1f690676030801d07ae1f7c0d6826504c60d5414a816b02da118c4ff4141803a01843c091f907ae478c00187f70efa06b43198585077a17440ce82ed05e215ac0ed85c30a7221e43cb87c7102622d40f68141044608c408787ed061e32541e2481384d201b41318295015d1fb610f821d061228a221dcab100c200743c5863308760bd43ac8585124e12e43dbc4250aba440221dcab100c2007400187f71b36228403c87b71f6210ec0ce47b7956201e4030801d00061fdc6cd88a10c6610ec0ce8c9f05920a540b68fdd09721574212419d80c200741eb91e3035a16141de85d105e215ac2e18539033a1fb443c443b803a122c3db899a80f3018400e83d723c6000c3d281ad011a3f6c2c283bd0ba20bc42e1856b0a7221e443a87ed1026067424582731072266c03c8509087515ae2b5857702212aee0c58a98902308cc4088065003a02343c58fd10eb243da499c3551265204600e808d1fa244f440882f50b092a9e0308a5f8f122fa247fc0650e8113ae27584d907c91f262b184eb084916f617185bc846708cc07787c914be29cc7cb47c9811a420418887c9090600743198f9705ea428c55d86968f9302348408311003a23fc7cb8a9d05ea3c7c3e4829b12ca208c40183550fee07c413482648f93341c2be909e8a6716641094233846603bc83544818c662b1c2124233811a1f24077853314be42047cb8d0904662a9a23fc9a9046a0d9e3ff893484670bd400e863300c627fc3c6800307ae1df48d0848108fe21243dd87f7104a10dc5418935044608c4119821f043a0c2414a82e9113a0d9c0dd81b90c3514ce07787c90a662a9a55dc8170aba2e046394533803a02340318ab10f161d647c84437886e14cc1f747c98c6603bc55d87c9210e2b0c67f909b15924272561c633214a341c8518d591202157424a8ac28f9303bc55d87c911fe18cc54e8c631e462b2479047c98c661f248528d071592428a3e4c0990d1a00740f483e70c661f2422a908921161d642ae881708462bdc212842709ea0fbc2d28b60959324042ae8ac795ee2b0e26e92e2957702348404ab1803a120c4ff45fd8bfa02fa553c82f1e3d2a9614a84c502d9188e14f86229547017472f46238552188a550c48b00b625ea1dec061035a0f5c4bd87df08fa11e423b8593097205ac1de816c953f0e2439a4a9d8c6626923a9c72b0b5216843a94a9598b24882549cc8f052a0a6c1648f9a877349dc1dc82c88bcf179c2064a3b86aa28d63ef816a94530a5444e4177990a0acc2768177018927fe319806315591cae23d872b08f1154e2a9844d084527f626f857d0c5e36cc95449a589c21fc493b498389be15f423b86250c5e078c0f38765096d115600286cb168211524b2c3111775240623d885908ed1bfe31986cb09be0f7c37f8900928f13b464284f3056603141d39216919f18cc696927709c23cbc25c83e70c860b242dd82951c4200440b64811811a43dc4178f4c8e3b139c40846658cca1b0c38e87510e251fd631987f491631c6443bc3af243d21662388d8d23a6482a426c553084520e613988948feb15c497047db8c3e189c2568d508eeb08b4107473ba0ea18f484c46d18df235fc16e82db00a9180603284c11b3627fa218c71b236e1c4a16bc8a524410ac606d91a9017a099c300816f874e074209fc22b152504f626091b481d71b8c09e408d81d6023409f863f0c8244a209fc16f011a03ac526408d82de0234075865e812f03bc0768ff2811b04fc320808d02de434c07580ef146e019451d863910f634b4346840b21ca439c36882d714520034710809721be) (ReplayFast.packedGroup 6 0x4354118c6530c6901e60768f7c809f03b4046804f00f240aa0ffc22b14bd076e31985650e31067636a921e80f301e40278a4880f306740ed807900ca053c07686370036013c3198005209a1574212823108fa121433f8e8883b703b40ed81ff009e2a240278cd9003601e40328633208a411c2ae8423084a08c421384b9090a3a1c1db82d7045608d480b8e090c460b2216bc2f5126a32f43ff853110c6267c29441ff809e20a40edc0ed00f2006c03284830462013c2ae904c836303b47c2419d809e2a3a092c4ed056613cc09280c480f301e402780ed19c241340ce904e8173088c13487fc80f32a14027c08d01720c3403c863f017202348a480b9011a3f4402780790172006c0d8808d21ee20bc4bb826d1e9a2a948a641b18036013c241806500f218ec05c808d000a0c4427f897b141621944248531084e450c2368b190b26355471d8529044615141df8056809f01e431f80b9011a452402780b9011a0c32027c0b9011a3f44082801b009e0c4403c863b017202348a1913d077a3d340ff871d1d8a453402e878b113e22a421a4079811a02e403c90c8817302e403c8fa9036201e43c1801b03b60b5c02741db817201e47d481b100f21e0c00d81db05af02e403c863309fe2194872855d084a123425c853113f246e20edc0b900f23ea40d880b900f20c443c1887f153a0ef479741b1817203bc03c868d03b6013c24181b11f36323c7c5882f0d960b244d18065257e3e9c14a84c5240d06c60d881db817201e47d481db017203bc03c801b0662417a0edc0b901de01e431981db191e3e2c7d09277153a15f425c92bf1dd23e9c0308a930771076e05c80ef00f218cc0ed8cef20b249dc54e857d09723c4482e89650536201c16b8a8c83b702e4188868d07ce31a403c81db151502e631f80b91fca10dc02780b90c7e01e400d910b0f0620bc4bb826d1ed22a948bc4437817218fc7f28437017218fc03c863300360c443c180650f16202c1098295155a098c24282831db510de05c863f086e3f9222ac29b016910de05c863f00f20c443c1887f153a0ef47b440b9886e294c21b80b9009e01e40328a391f6a1f0c4bb826d035a11547f4447f86f20c0222ac29504e110de05c81b1809e120c077801b13fe06c403285b68363120c118855d222220bc7b940b98c6610dc24180b90622294c7f6833100ca157400b84251cf612e4141846b04c6217414a919a817310dc24180ef0c66001400d8331036227fc02f8f1f1d2e0a0c13190a3214a15741db80b8886f10dc7ed8cb51fda06747f744378c7e03bc03c863307ce10dc8438d07151a2a744c192771e3e427c25c843b92ca0a6c16b8806886f0414188801b0c7e01e4319800507ce10dc4c1817715163d5c03081ad1aaa0f5c3be8223045a478c44e8e41021e0a54098826305061eb221bc311003601e431981db151645848b286e30aba108c21284270972266c09a8ecf0f1e0a0c935821283b72a740ed83bd803601840d683bd07ae17448f180f5021d045e25c81168173176c05c842487732a5451c433180ca06c2186c0ef21010b9e00882338872282a118c63313b905763968d62826b18cc44c88ab0cc9013e027813502ba18fc885415d809e08c40fc815d21fd08c609a804f046208cc87f801b0d1a18ec1f3898301de41ac883910d1b36228445587af222508ce0278fb48463013c0fcc08d21ed04d602780ef00f2023431990ab215a414c7cd8d15153a006c93b8f250972137426883bd00c206b40b687f50f021df42e882950fba494407a826702220d542a28a5c809f08c4119804f0c7e04d4186863f153a3da209ac63f00f21e0c0fc8fe4809f08cc1188079132201e441780ef020a18cc3c1887f00c206b409a87631f52006c1de85d10efa03f407a92510fda04444b38545009e108a119c231011a08cc31f9148846701e404690c884630b9c198823304610e3e14a8309241d09b6319896a846320bc1184233846609b40fcc01b0c6601840d6877d0fda07e411d81f700c20f5c3ef81ad013209941318355052a05ac0b2816d0b2606240c584b9071e11ec767426d81de421c68390a3033a4292119c63b07ce3f847ed8a53196a27f41368061035a0b241198fe886630b9c21b801b00f20cc44178f2b18ca3cc40ce8f32866301e434683b901de0cc40308cef20b241840ce9062877303bc03c865b15162a344678d2d0d950cc63c688990efa1a3403c83e70c6610ec22a81ad0fda088c23f83b9066227aa1dcc0790c66433c69183b888ff01e431990d11a520ee222ac78d11562284077905b20ba41643d7906288771bfc22a443785ce1a3407780790c663e846478f8b153a1b2c4d1927705924afc7d3806109720a540b68a9517b616ec7d142e7878a0b9c4bb801b0c7603bc04690811afa44f48a1914d103e3d346cd88a1115610d63d79152878b02347e842e78d1a03bc03c808d218a347482b8f9f103e1b2c00d8f290b8e01840d683bd0f021df42e885310fba494407a8529021e164c173816a8663109c21184210a8a20f2138c4c5152909b631d8633084a108423b89010b0214546d9845e82ef05dc4a3423389720a5454a41b18c661d020aac4850b1d021621c920c80f308cc04281b100f20194030815504da29cc77c8a9d1fb509b60818a9d046d05563468233010a06c403c806100ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a3d2c7183a10bc6bb49278022006c60549239446249c49180ad1219249e0f381e113591fb62c9835501151a6e0f381e50d350d2e31d87ec834f4a140d384430696233a481c485235d24062c4852a91ff0b64074480d8c7620322bfc57f0baa0f9246dc3ad0256073a1c2c3850cc5231631f82028d6318cc35848198a3212ba2f5c64104050cd669082f519410b2e35585ea8587195c16542778a8a14aa034c22b003a10b43f18d9111b6103c1b8884b10a61fdc404878f03de19ac108836d066a15d45d2806904ee231438f42778586206413b48db8fc61a4c6c84497867e125a1e0ca05045a0f040424125824a001a306c6490c691816302860c82d701840b548d7a5c213da467c0292511223e2b8888e9163193436d48ad9e5e402c0d6905e9143271c0bf408385aa020c149451f817a236c060434d8a3e1bf2021c01b073608a41a68042820304cc0068100913b358c8ff91f5068a18e43964491892211e2447c57f0cf121e62198ba490ef017c242846c90eb2b140e3847a90b3474c24c894908f521162f983e4907f101c202857f249120f602d8758903b08a440e88a6907306ac05a46238caa188a0aac01302a90a36012828c827b018c09e4837802e240a122c64b04891ea603187a88bcf195c2f34829801a48322ebc9710bad184e077861286cb0f641b2430d8c7e0c322a9c6530aa519be31f866e9043005c5174199804606622aac6490aa91036324840c84f336bc13c481f855a194410e4813845a35520c1c85103050ad632a82ab1b5e20fc15a453789be14da408c51b167108be3ad822e8a7318ec29c46bd8c961af23e4c64b0f911fb6126802104090ad60b882ab056a46423f3c4e108491f5e91089f7081d1f266d782ab11a205c4131835d04923a723e3c42d115e476440b88d68f870c5c90847c186aa099a3d7d24f1b6608fc606827b0f5d1ede242897a8f6743e43259144851b0814103823d05190ad618e82b5044107660ec81dd021d1ebe183830485b71a1c16d86fa8f5b192c32a91768f2f005c4f045398c9614e22f2c5e5055a19441338797044105d60ba820c8f2f0e8c1b046658f1e19923c4c80b17d10a26144835704c91e168de877c8f0718846a8476386fe1aca042c01b01091d663c48bba8e57113420f471d835a2272089c13302251c0602783e7000a0c3414286250c5e1b348df46f9800a1be237fc28523b51be6186828507aa0f6c64646cb80221e2a0b5c1ad02d5123684380631e3d10d6329848c861b0014142926885a30c041428206822f018c50840558df20c34324865300aa045c00e82d10d9610d47f88a7322ed10d63248653003a16ac21a847b1086212427091951b36224c7b142d18c92194c32b864f2212443c16891148df303b41868055022e007432486530c9e4144824903d05a31b8c16841ed80c207fa02ac11701da01540f6830d0ca61924376d0371fba29cc8ad41ed80aa0c3432b8653220101560f68483022e0074002830d0c9e194c32486cb00ca1bb46aa8a0b0f021df4111822b0452109c3d3919522e23f8c724919f12ca015476b80db1ec51bb624180ed01de007400290490bb2414481e822b0dc607fc49a81731e1a1ffc1348273102e46b47458b190bb6036c70646cb81da03bc7ff85df14e6424a35bc74d0e6507b618686570ca644420b9c17303d91aa61348697852a1f9a33fc7d703dd199611588ac8bd7202c10844358b56356423d847d08690b5e424886505ad177e0778f988bb303b47c445b780c206b42db83d68ba301840d68a3507ad171e45887128b77005c38045b7a3c604522c7c36101150b2e6d982ca8b0b005c4fa4581888e1bea165d24f178a08fc606821f040a0b2c1d592c5060915ae27681f285af120c03282d68a732c741208205246e080a08bc117061a19243299172808b4b14022448d8e321c4c43b842489130ea43a644378bb212da0bbd28f05061b32092c12502ed10d61f8841b16c10cc62b8852885af223c1f642339ffe0c448364117822e013c11986350c9e194c7f54233822e08cc371830d0ca63eac329804f1fe232ec21a82d19ab211f421b411784660c3432786530662461432980ed0cae0c9c32780ef0036196c346804f0dc6045c23e8437222a41448538dcb06220b4494789cf05ae3b8a21bc5ab08f612e420d85290a621e1208bcd5924f211dc88a9051214e045c7bb43318ca64392119c2331fb63ea402780ef01da0c3432b86531f6e3e247cc8cbb066210d694783bf802e39f21dec55d1fd90b5e0c58a7c846708cc16b43b98622280a185c30b0e3d08ce02783e704660ee4241830d0c9e195c32980ef0d1a196c1688d0d214241b494786e301da12c41938fff06222ec21dcc30d0ca603bc8444233809e0f9c1dc8483061a193c329823301da1a3432d82d1029e412467386e3251e273c2588abb1d150b4637c827b05a2098a119c14f00ca120c18686530cae193c00d865b0d1a013c00283e7066208cc6a9910f1c564a3c37189cf09623ab40c586d115310ee60a7868d009e0f9c18686570ca6365488080ed206e0c9c188928f139e12c4768818b091629da186c04f0c690b5e02782d7046203bc83042d7809e0b5c076801b009e0ee41868331046240321dcc04f24450cc624180650622355427f877d1416198445091950bbd0c3611890b285af) (ReplayFast.packedGroup 6 0x260c1ed83d507be0f346658cd116f230cc116800b00be1e12061c98319c2370c6be8c270df6030c4a0842f1ad1030e6138d7d0df610cc6e181e703c236ac1ed81e307be096448f819b11fa0dbc691800f157e33f4061877d024e05440ac8ab88187079c0f09195141a083c25c80c286df254c1b788ce8337254c1ed83df04b2116c312803b007a26440cd80290c82080c31a82850e0614843858a7e8e07079c0f081e511d6260c1ed83cd11f2043419088f08df7370c22d8d7d184e079c0f08dab13060f6c1e686fb0e060c844b3470388b6260c1ed81e103c60f342a28abf06420f6c1ef825903ce078c514898b13221d941888cf3187e002c02e88868df7370c22d8647150a259c31a86fb05661d6c2e286710db11bee1ed8dc3023e0f7c0f381e11b56094432392310a8a250422d8c271afa18bc31286fb08221a2442588530e061fdc3c78a7f130a049c008878c950b079c0f08dab13060f6c1e6832088b718ac317845d1282116a53ec98319c129de52f83111aa5297e4c18ce692f301744bc48fd83ce078c0f288fd00722532096c0670c5618bc013812c8997079c0f18c2f0eca323a03ac0b3099601d252ec1e703c6007c0484a558c3a079c0f0862f08ce02f415984ee94a3319400c8c5a93db32740c58c44932329444c88d3e923f34dc4f68c14806f079c0f08037123e028455a4a51845208b4691492183ce07844904a3980361e3251ac01d03dd1dc6315862f08161dc24a7ca51129e03e452a477188b61dc2517c2f5166128a631583db0c5e0f7c22e8259165d288e6368d370c3a079c0f0862f07be0f346bc82bd09ee0a6c49049fd93fa302a500c1270a59256e24d895a93fb002c61743ff87fe14b24fbc64b12f927b62198d3e936b0f7c1e682bd0c3a18bc27886ad135a00dc21989b485a30f6c0f381e307aa18bc31280290c8206343b282d10965276e0078229234926d614d8da2935b0f6c1ef8259183a3054612829b163627b45b94985982e34d440e8d188f0f110c3c342b783ce079402880530446109c15b419783ce0794011805100a6115c0cb49839b8603b40f081e50ac204a24bac00d002630124b8c55d2415259e0f081e512ce276c4b6810d1401259e4b38ba902122b6a4b3c10b020e2be24b1c61d0c5e13c40f086ad12ea2edc0838b0092a7254c4a38d5a902700344094953928e357c2198c16832f0f6c0f383df03ca088c12c8197056d1ab64a98d730d5a35e24a9c4c1098e362a49ec405084e2e92492c021032d24865b3892101462b0248bc1e703c213b405f48ef8aba47ca01bc1e703ca26d44928037163522fe0d687e583c222fc56e47b183ce078c49e46ad897e1314636469b83ca014c939805085fb10e461341c187b60f7c570409b88fa18bc31283e7251a26b435680ed04d207041f3862b07b618bc1ef83cd11de0944190809b1826331434d8d1506221fc422d8d1d085e2cba04dc3df07b609440f383d505fa026c6078ccb0f62321c3f2895305ea00e448b409b87b60f541ef83cd05fa258c6058b450fca03bc04d842f12e1258e00e83db079a0c840f081e312c6305407782f5062230448d08acd02a2298a4b1c3db07be09440998d4d12a7078c0f28229114e25344c287ff102e4b7a477c1e703c236ac134869b003a23bc62f80ef190e258c65f48ef83ce07846d5826901de026e00e83db03c2078c1ea81e50136302463182fd18b604cc17a91a112ce05444a9409b803a0f6c0f381e107aa079417e86cb1822322c09982f511de468404d89668d9700740f381e103ca01840d68c4d0f1646843ff82f52376302c01e803b11d51a6e1ed81e103c60f540f28c13198a319400880ef191e0bf467781331b3606b44b3884925be252a0e0c00503ce07840f2805300a21a6c21380ef191e33bc00d81c11b56313463241c187b60f7c0e046ad935a0f9c3178625251a09a423e861d03ce07840f183d507be0794365898313fa022c23d818104ba288c09480bd000e007c14986ad145213dc4fb86349453106c31a4a2386aa079c0f080070012007c05e892f142227ce49783db07aa0f7c1e68c6519de33146478c3d035a27ca4fec9fd000d284600e81e703ca282c00184270fee2fc402c49fd8d9626b4238898307ce18bc312928d07aa0f7c00f82930d5a119c1ef83cd0c6a27dc15e826707aa0f344f281bc93ef0f6c1ef864f0c8a094c3f9498387ce18bc312928d07aa0f7c36589ad000e007c14986ad130627860f381e11b56187431786352446194427b498388f6260c4f281be9307053c23d83d5079a16ac1b082670c6a488c32582170fe51b2e4d683e70c5e189494682691306049c23889810d96304c00e89e08d9711f44fb84670d961ffc45a88a713f227f432588b293fb312444a8c7493f3319c44a8c3e93ef0f6c0f381e107aa0f7c1e68c3d112a02fc63249f58022079c0f081e51416000c3fb88a72376319c665803b007a06b447549e1a3420bd460549dd8f16468440582e185c2084a4e3cc6d0ba2333a4d6c3e710e318bc31288710959260e4c089829347181c6324983811609741f3862f0c4a4a341ea83df05261ab43578982932308d41168d14930707840f181810116079c1ea83cd017a0d8423d861d0c5e0f3431a87330d9e1d3432984f69247079c0f0892292ef079c0f2805292e31fc464e496b809e)) (q (ReplayFast.packedGroup 6 0x18ac1ed872d06ce0e5c4c183db079a0c8412880c9007a18ac0f3862f07be079431a85c50c820af422f8263004207dc028439786ce0944064862b0c5e18d4320845f0042001c0278d6e86cf35344c18ce107b60f7c1298983079a0c841b3836f83c2078c55f4367862207846d28d2d1a0e08ac0d68aae853b079c0f183d507be18f43c9829284a3032401e83df079a195c327841708320af45ee8c7b1a9a260c1ed83cd06423384188825112420a6c681425183ce078418888bf035a2484052890881a3137c15e40c981a20324324842281a3260c1ed83cd133a16c401e80c90c92094431283d50c6a034431d86370c72260c315861d07b6079c0f081e30c5e07943948abf06ce12b41b78593024e149c57f84f5000e0a74004873506aa0e5c3458059044635346aa8c5f197e334466c8d9b05ad1a2e00481e703c600ac04a826914be31ec2e8878b19e6304467787ff114d0e5e4c18cf718d61744666436f8c3a18ac1ed80c90c921ca431a863b0c6e18941e68a7f0e9a108414ec3db07be1b5414e82630d121a2c1cb43678c3a18941e685ab14fe11ec26f874c84a3192431a86370c3a18bc31283cd1b1a360c27a85b10e9a16ac53f41598aba070a01ac1e703c20794486803511d5032606481c3079a260c1ed899d0192195c31a8d8d007a260c30e83db03ce18bc1ef81e51b06087c27a822304a20d9c497836f04b600b4029800902b237046438661a34624d20acc3db0192195c10f83df0c6a18743178d8d007a360c27a836706de096c128892f02b10dbe32b8db30c820f6c1ef825b0c5e189431a863f096e35620acc657043e088c11082951b1a12e40f381e500a636cc00481590b6231fa1b3c3db03ce078c1ef876511e6096a0acc16d0f16322c1b38cee8193079c0f280c300b2309c4c183db079a032406183d507be0dbc0ac8ccb16f2331400788af0f16049c030808b06be32fa2d8c6530997157421141598186260c1ed83cd064226446a681e703c20c440ac8aaf1232028c599436f932200f44c183db03ce0f340f28c6718be0c841888b2f123200e44c342cb850a2312064c1e703c61d940f280c300b200f44c181e10c5e18941ef85b1000e0324320818d040611f413482851cd612cc12882cb06de303c6048c1d180a302c60881ad031628f4512866114610dbe0f381e30eca260c0f2836f18be31d46168c5b18c608b4099818b12990dbe0f381e30eca07a44c18895186631242658c37045a04cc0d69218859727e460a40c983ce078c3b281e5018601641b782cb0d361bec38080c91a6a013c02a8203050a350a380cc17009e015410182851841032611680c88df731ac027805504060a1463b469b9abe013c02a8203050a367a064c0c301910b2e0f381e30eca310c027805504060a1462540c983ce07840f2800b01922414476810705950dbe0f381e500b2260c1ed83d507be0f346078ccb16f230cc62f836f045a1a6a2d8c1e703ca030c02c803d13060f6c1ea83df079a00a42d88c0f19962de466686fb18bd16c601481e703c61d940f280590b62353463d81e703ca01646138da50df7079c21c822d013a1a6e064891a8b63079c0f28c1718d6357c69a8c4319320324116813311d90dbe4c183db07aa0f7c1e68c0f16f210e466640c387b6079c1ef81e5123a096201ec3db03ce07841ef81e51b5600f423380c306de16c420b89288cef0a1424d86b48b6318bc31580c3007a079c0f281e11b560f6c1ef87f304a600840298459084e0dbc52a8633017a0acc14a8467097235642d5849b01160d5412e820705d6260c2d88d430fb233622d8c98307b60f541ef83cd0b62333c66d87d716f116c63ec8d371a8e1f5c69f436f818600f40f381e11b560f6c0f1862f0c4a0f7c31a836f0fe629541298d590eca2efc32084b686df0f6c0f381e11b56079401e81990c6a030c233862b07be0dbc391825300b210542fa436f809e35a2061c03d018629544c1862b0c3a0dbc2d88647000a159c8f345b183ce1a6a1b9c1e703ca008c22b805286df00f40618a5503ce07946ac8635116619dc57a425186be16c404540c38c5618940f2803d03ce066422780530a86001400481e1017a0a546d58a011a9a260c1dc8ce0807b079c0f08dab1306309c06180bf007a33841ed8d4d07be370c08f825102b208a469641518c9225f201ec1e703c236ac6a681e703c236ac61380c30fe2245c05e80bf097200f44c883db07be096414a815102b3260c1ed81e703c20f340f283110642261c5578919021200e459a8415165d05464c183db07aa0f7c1e68b79198a307c40187f7126a321a01ec62f07be1bf41ed8259052a079c0f186250eca05441b784b30df60564213818d007a367c21c8d60807b109c0c681e703ca0dcc6c48c4900be002c2438d55007600f447a4373887235746218d6500be0dca37dcd471a7e30fc69d805f1a860dce371848713310dbe0f381e30eca18bc31282850c7e1ad41018029095d05660f381e30eca0a541ed81591b12368c624805f00161e2c40588a904261b1c1848da90ea20dca0acc1e703c61d9431783df0dfa08b4107880b100e1e8c43188a5105205649108d8b189e066e02f888482b3079c0f187650c5618bc312815908be12bc5258b3f033602746218c4b0e02001a0cdc00b00de01020acc0290c82080c1428ca882a3) (q (ReplayFast.packedGroup 6 0xec6b4803108fa027417380730072128c09687f10012030c6028c0901f336e403840c38012026c2138a7d007604b40f381e500b2030c6c681c30972151407c816d071e16da07cc073025a1fc463d409b80e600c401c84a3013a35a423e817f141500ee6b48073006200e42518c37002e29f409687f118c6300404e847d03ce07840eb81e303ca1e343c588490ffe00ec608809b00b2014c111802119de322c63989d903de28442b9853506da0bdc07c92df04d6252c47481bb0372142430d409b9ad201cc0188039094630dc00b809d072900ee0968d69006211f404e82e719fa192403981bf0073341c6b480730c4a18bc01884b7072e026c493812d0fe2027423e8a0b084e1df4928878123f225ec366800514fa04fc173815d1946316c32481ad084200ec25c8039016105762138a7d026600ec0d6815c8077109c53e81e703c2079408888eb0a8a00ec21181c324321924061415d8a6201cc3f8803118ea14b43248471084104fe018847d013a01cc6b4809b0c5e189425b8397124e04b43f8897b0a621df492886cd000a29f46058c09035a01c407a8277022104b60188d69013618bc312813f096e019c1cb86cd025a1dc4613412d825a306209fca7d027e027403980311ad2026c251815d188a005c0be863f036e080c100802105d6306464e89ed038304cc50487bf01fd06de0be80730062128c0ae809d1ad211f411181b718320b9c6bb81c11b0106de6b48c45002e29f46d98d551a6d05f66b480730062128c0ae8c45002e04fc1ed83df1b0206dc0e0817d04a506de0db809d02ba36046b4803108fa079c0f2805918320b9c0e08d76836f05746c0862b0c5e070422c417d80e600c46b4809b130618740f381e10c5e09941318dab055a0d544e384f725b905760398031094604fc04e8d690136079c0f2815d036e1e34424817d038209b417e842700b2092c0f381e5013a1e3442482fd084e0164111877d232a00c46b4809b099e354a17ecd69006211f46398d3284db0084406417d827e35a404e80730062128c0ae81b702fa10bc61341c180e6191c01881bf894622ca0dbc0311ad2026c004801d002e004461d880d180905760398031094635a40ae817f802e31420aec0311ad211f43c68849136e282c6b487810fba00c423e894712f614c4317862b08b2057403980311ad2026c53e852d0b2611c42338c7513de05aa0aec1e703ca0014029413f813a35a4018847d19f2057461b813f002e0c5467e413f80e604fc23d81bf00e505f66b492d3006104fe018862f0c4a057409f84b682bb00c46b4809b00ce0e5c0db86cc827f187431792bd09ee00f4688409d9a0e018463d812701160f541e6809c825b35a43b88d7c813b00f41b040738c5e189401884ad095e027409f807303c607840bf835f1b8d02760ae80311ad2026c312862f095e019c256862b0d9a05f4096923108be369417e809c825b00f45f183df079a09440968947257a192c15e417d8c4a18bc01884af095a0f841ea83cd06c105760188d690c4a18bc1cb84ae827f00c4315861d03ce07840f1862f0c4a12bc43889e9000a023a04fc311145a01ac484407382fa0f82038ca7d07ae1f7c03940319ad200c4004801718a201be0f381e3012100c66e38d59006101b61b78dc68063371c0f081e3157e341c6e3803100ba1e043ee803d013e12140388c7b090a29f40f381e103c607940d6806d146601bc44a818b050a32a460589251335027e02e8a7d193e31bc0c58073835a05943f685b080e331ec02e8a7d03c2078c0d6806d146622540c58c0b1422323a036c1e703c2078c0388a3300da243a038c1e703c2078c039807111f500c60a78dc703ce078c01e80310eca311c616892f09fe1df44328849232a315404f8bbf0c6a013c136409f94fa19543268c3f12ca313a018cc511b8e00f4018809f18f61ec453e85d10b26022c0e08309143616da04fc1e703c602541458a5d04d200f453e83db03c20f541ef83cd03ca027c03081ad00061fdc19d813f1a3e304c9258483026625ba09fc06114fa04fc60d84830d9504fe4c188a713ea120c69d409f930631bc6328c771812019424189f48063371c0f381e306aa022c09380030fee00f4018809f185a319c04a876504d22974345409f8116049c00187f70f1a212443281e703c6057409f87b1012a0a2c1348a5d06762dd404f433b984234944538d42827f057453e81ad0116049c3be91950b260f6c1ea83df079a311c61e8c3f0f52313c19d829504c209a4149813f257a312219dca7d183e1e440b68c551892311425c855d0a7619343ad92bd083a0cec389415d94fa06b404585930c560f6c0f381e30eca311c61f87a9189e099c14a879118aa311408f855d02b909b65ba8c4a806300f41aa808b0b26079c0f180310eca311c6168117189e1944156826d0c6900c61aa808b024e1df400187f70f1a21942c98031188e46e401e8c2d098a3aa46274031807a022c093859303ce078c04a826914ba099c14a82ad006207c48dd8223134629f40b686ad0cae2dbc38e403194fa319468f8c13006234a2345cc65114e3022037c1e703c2078c55e8a2700de241a068c3df079a1fc406845b1835a2d420e0c1e703c602541b3839704ba070220bc0ef082d0e5e00f839714b9105e0f081e31b4d0e5e04d86cc86cf078c0f3876483ef) (ReplayFast.packedGroup 6 0x79401881e7033200ec31a409f879a00d44c183db064a09440188a7d07b607841ea81e50c6a00f4320809f0602181417a8d2c807316ac1e680350c3a1d2401c864f09be1b5c018862f07be343c0a88e6a80730f341ea83610fe2260c01a83db064a0f7c13382bd0cae087c00380390c69027e0178caf18b6045c64f409d8062265429087868137264460e8c1304563052039c649246100de01e892e806b00c4315803700e600d404d8527113a179204dc0350062472c04d403580e60f543128031006a18f43a783cd011619741b0409b80e600c401a864107aa18ac30e8625079a026c44e83610b660a74132409b806e01cc01880350c720f6c32083df04b618bc31e8e6b0c660ab436c821b1a2e099a039c035006201cc8e5803b87be00c431c83db0c82096c01d407383ce0794002803900a200ee1ef862f006218f431c8e6b07aa18943a7862b07b61cb43208a7d03c607946968db11b6e369461386e3046a265c5278b4f169a04dc09c856e8073023401886390c820f6c0f383df03ca096c0cc8d7c806f00c401a86390c560f6c3968633130618741e683210e2a00ec3a58039007a023463d81f7006d00ee4c183db079a0c8401880350c7218ac39683d50b8a00ec2c74039806200d431c83cd0c3a18ac1ed872d0c66260c19087150e9600f463d87190a8a00bc2ae8039006e1ab44f1892f1402009c1fe806e8077049c01a8633006218e431583db0e5a260c1e683210e32151432083df04a618bc31e8e6b0aba35f40178a7d03ce079444389e3084e12e402c86db123e0a541dc4035a3fe00d49538231007200ec035c03103c6079c3c9802f14fa0f541e6803d06c2022c13282670b26049c134829500e601ac1dc8cf280e700bc53e83b9187d01ae4c183db079a0c840178a7d00d60ee46de406b805e1e043ee87a714fa07840f181e502ce01ec23e84770972278c0868954807700f46c24039806e0f7c1e682bd0c3a0f54317840b09ee099c0de847a806f260c1ed83cd064229f40ca8a22806b00c4953802f0c3a18948ff80350b26049c2d9803d0c6a194c3c68865007200dc011845b080211f463d8d8f0d5a11a201cc98307b60f341908521007631ea01bd2a7006247fc01a8625128218d432980370c5e0f6c1ea8409080e12cc22d8039050a0c04445403987b6079c1ef81e5143100de093802f0f021f743c6886507be0f3430e86250b6600f415e859314fa01bc23e826706aa31ec356816b08d233ea01ac03123fe4a9c1ed81e703c60f541ef83cd03ca022c1b0803d0c6a25043298037004e1d943668253007200d420340398062009c037898307b60f341908c7b0076148c4c04037879a0f5404583610c6a194c01891ff0c5e0f7c4a086fd254e00f415e861d09ea0d544c1802f0c560f6c3128039096601ac03983f305a225dc396825313e631ec3568923135a247c114803680e700c41ef89410c6a194c1ed81e703ca101c296845b0df22862035c00507fd00e61e683d501160d8401e893b254e18d4329803123fe18bc1ef89410dfa0af430e84f50c560f6c507872d007200a401183f904a631ec491891f136a35f201cc08b254e0f341ea8361006247fc01e86350ca6283c202845b13060f6c1e68321005e29f40f381e5000e0144291822300763554633403580a2116a019c0050a4a1022017c009005e00c40f3806f006600e40f2805307ea00d41e6898307b64a9c19240358072079c01981e1005e002401881e30f2601bc6d580351b06260c315861d03ca066402983f500764a9c2b3403b8d5a187431784f514fa07943f28963021a04244ef4033807200cc004803107b6079c1ef81e500a20dcc1294039806600e46098019181500e601983db07aa0f7c1e6800f001a492a01aca5100670d9c017c02f006200cc01a801500160dcc6094035806600ec61d4033806625d44fe40338062079c0f28457049a0162017c009007200bc01980130016302c6d980350a8a324c0f2803103ce066464e8a7d06220ada01ac0130016302c6d98c9303ca00c40f38199193a002453e81e100e601ac0848cbb006a026c0298427017e02f425c8912813732bc64e861d03ce078431783df079a079462d82bd09ee131c43788f680d7004c0058c0b1b66260c1ed83cd0642079c0f18a7900d624c2039ca7d03ce07840f181e5021a25740358910806700cc62281e50062079c0cc8c05001a30ba019cc2f189200bc01c8a7d13060f6c31783df079a07940068c051b6630fc62a80330212043401a86fd189e01cc62586e30642279a039c0310c82002400082cb2526088c33b847d0422311c4058863170500d6018864123fd00ce01c800d180a36cc61f8031032e00e40068c051b6630fc1888a7c805f00240f381e500e600bc019801300a63012019c02f181600244bb402f83c2079401a802f006625b2039c03918a229f431581e703c2078c31780130016026c039845d1b66027c64940738062079c0f280728137260c1ed83cd064236cc60540738332302a01cc039002a00ee00c8c2e80730f6c1ea83df079a30f40098c8e806301cc20b8073006204b401c84a300761924459403b807601cc0188039094604b43f8809d1ad2026c6248c75002e01c40c58ca2813700ec03980310072128c09687f1013a35a423e82e70136109c0618977180a302400b80f88187)))) (q (q (ReplayFast.packedGroup 6 0x1a1e26c843f083d1a1624980d0869308ac2aa41919ac647fc0c891f484eb34142b286530bba34f407684eb0ece0d2413a408b89a2022a0c8c637032224048db46798a5e14b40b4c5570a820342049c05d02d1024604892d501250f6e32983da8cef005c5504675885a2e9229bc04f060b10b429c84fa84ef18e42118421060a18e417b4275a55a4a7457b827501da0cdc3b385370fce1b242cd82768c63478c088455181da15440a1812a807f2d9401f459183ba077c0068a83007e1e7c3de44e98256164438c439589d20e52317c5d301a118ae3af831d245918966bd852e8c4748d42ed417792d605da073c0e70c42069230ec011003637f2301c6030036005c0088dd08c07180c6f9800b1ce1180e009800d1ba50cf602d833c8bef189c90d439180c64764431878b00120e422f9c063239917ae2fb8bae8bcb06ac2a2812e8bbb00142e2c6530aba16e629785b38a56109457b85f30b964ab406845b18aba17d21bcc82b0e7d0a761bc829c8b03192434385810d050bde2fc82f68997110c32484ca8b4318ec919458f8b12358a2bfc433105101c622b8023137601c400344c38c9a130a0d4c055000d061e296852b0b36153c0684181830e06041be81a88afb131424285688083010410745738cae087a2b7c4330de622d22b1cc890d522f720cccd8d038614340cc4555908e07ba0eac05700a2147422c4185830207540c2453d8c66158438c45398a8a2da41f74089975616bc644835f01120612283c42f0452141a29ac483188114261158a34853f0a7c18b80c889e3476440b83ed881e335c1f640a58b5a0294297409d8ac2027469e44eb8abe030a26bc4d7206e157c89f44d78aba158481240a58b5a0b2c2964041814a0102061c0c30a5d133e2128af701f10ed62d5852c82130ed408444c38eb61b62257c8b90eed12b63138583038613da24bc7c5088a2c1a248c5f309e9123e1b083a504c5120617a905e88a315042288a0e88cf019402e8e7488a3150429483a3082a2244310861f0c2a18f431c852d01da023423c85670fd213c422890f71fa240ac8648a732285116e7c88ff920ae41ec539906688a3493415c870f11750e8e20180050a590d3e31c8cf10d0a0d3c4c78994832b0e8c0ca443d86fe03220e9c38924fd03f62fb81d281e703cc4d080f516a903ce07e80f3134d07561d381d48213180c0e8406d8a3201b2083c43d020e264c0868986820f041c0848b34887b2adc4b0810b155d10660468006882f0de41d280c887ff005413984870dc605ca017c0290cae087410f88cf0bd60eac01741179a1e18f46ba811712b50fee29f80d087f3144c47f43e58b1a0f7e28780d087b7158c21243d5a20a08d485743cd9f3608b47d1439d845637c21cbce1b102a38621cac4d701a10e3e46d81d28717168423c437385ea3f6a1b7c2f51fc10db617a8fe486d3195c9058af70be603421b3c1ad23f90d262f985cb0a7e07dc068811713550cf6009818b0b6100f6094812f0b1600f219dc08d0c690cde32482750ece157c09c85550be6011457b859f01a10c86188831b8426479408a431586ae2282123c253000d090e121824701910c362ee838b03490c16286845108090bf62fc84050a1a0bda022c52b0ee614ba017c02f00890bde017883e85a300bc2bf42cb805e223a164c02f10e90ade0178678855f00bc248429d805e125a146c02f10b109de01788d684d700bc146425b805e14e2129c02f06190946017928e843700bc31141f7805e13aa0f3c02f0fe90796017875283c700bc24041e1805e130a0ebc02f0739071e017843c837f00bc2be4163805e058a0dec02f25c906ee017929a837300bc15741b7805e474a0ccc02f0691065e0179270832b00bc74e417f805e0cf20bec02f250105ae017833682bb00bc93b414d805e0b2209fc02f0a7904e60178368826f00bc554412d805e285a093c02f12fd04660178948822f00bc31840f9805e071a068c02f07c903260178304818700bc31984250be62bdc295867d091d027e2c481930e5a0c6c095409d8c660c7c10f87190cea0d3c2c4872c8117124c23b40718d7a16e408c8343167501b60438da080d700bc32985cb0aba2bdc4228424807b0d0c0a64039805e03b401184450abe107c21186330072101c3b38ce90a1a14fc422402f80da00ba01dc4c108dd00e631989ae806f15745af40318c7a18d2017c61d0c4a00bc01885b3079a0f542c7403592ba29e2018c0350062078c0f3879318aa343402e80391b0200ec0f08dab00d500be01a8d0d007a00c40f181e7005e1e4c01b8035007501be2d5847a805f00d40188071004e01bc23e803d18fe022c01c8035005e366c4328d951b02026e2608568811700d46864071806a343401b8035007a00ee0178c5518fe32ec0c58070807300c401c8029004e0f3430e83d50c4a00ec1b0808b0b66099c13292d9053a343c4f080d0807700c412880c907f618d201cc03102a20f541e6803901160d8401d80310c82094431a403b879a0f54045836104a2079401881e703320f6c1ef825b07aa0f340458361007a260c01a8325043e07dc63d4039879a260c01a83db064a079401881e70332078c1ea83df013a00e432786350602190412d821f013629dc5238987164603cc65a40398c3a189401c85b30062164c04f8521007618cc20c84068077) (ReplayFast.packedGroup 6 0x18e40ca81e705ea1904181806701061b8c07a8b89139a1a4c34780f3173a0e243a7862d0b3a35642288b991726118c81781331c7d03d6075864106060bd4319863d0c7206540f383f701061b8c1fa81dd01ea27240e9868f14e21d3c316859d1ab211444e881a113950776075864106060bd4319863d0c7206540f383f701061b8c1fa8a690d261a3c0798a7107121d3c316859d1ab211445368a6b0343118c8ac4083973629bc07a89d280cf03ac31e8641009e0c341b48b9b17462e344e985c10ed61a540ee857716ae0e1c04181a503424b5c496806708a22e7c282825717290da6075863d0c82013c319876f0dce1b941b4868f16a62e244e48387010617040ee8577034a068496b892b00ce14a42288b8b0bfa2e1c6bd85e311a62b421b4c76f061a2e745c789d70d2616fc0ee857716b20e1c0d281a125ae019c2288ba1172e095e2f187d104ad07e631980eb032a06740028421038617e42a68523080614340688499105e0a3a0f3cd7f0dee10820cec0ef02ca0bd40ca80eb0c820c0c31c863d011a450c8409153105e2a5c37180ed039a3d343ec902a82cb0654046914d105e05940ca8f6f00c2018c02d80eb000a03bc8428e95093a1c5c04584dd03ce11e4201859b0a4e11041b44165832a03ac31c916f011a453417a86330e32393c533855d230904d6075863d011a452207dc0ef212103de2018523038503c67da80eb0c820c0c31e80f1221607e417a80eb0c7218f43208633220e443437191110aba299c21282550d361bdc59540f1811a43dc07882f501d618e4319910701ee157488840f794ce13cc7148f3700c61c62078c1bf21fd03ae07880eb009e44b40ca90f081e31b2c0ce81350eee19cc077804f011a18cc5398311146e01840d6879301ee033c3e587e1159e0454078854502ca0d541338295016a12e4212911681ef06b403083111016209c109829504ce0d5417480f701f62b3c92981648f270c443c5878107ae0ee441387dd23c60a54087826706aa4b340b246d58456006433042fb80260f5a075c04f01da03ac0ce887281d7013c09a87770daa19cc3c980ed05f61ec43f4901114820a6c07547e9809e04d43bb86d50ce61e4c17d87b1087643c236ac6730daa1fb43f882f50fd11fc617d81350eee013c3e280ef01da28dc52081ad0f7a0bec09a8777009e12e426281b7223d1fb617d81350eee013c030806301de41dc837833112e11fa600c86330f1646843ff882704d224d411187fc8fcb27bc17447b1826a1ddc02786330972131421281b70a8a43ac14d80ef01da1574837901b0f6206b418d47d9835a2b5a3deca95052a05323c9c57b0f8a43c414d822b14ca307a09ac82f0fb21e4c36a865b009e1f1434686430daa03bc0278a370f7a03b452083110f8a0194339808d0c66001488b8125225a1b8c89988ef0aba12e42118427026a1e3c3c6821300260a544338eb68f8b293431f91288f7b0bec54e804f223d1e4e33986d5009e03b480f8a7311811dde0278f428e3316344d487fe8ccb200433246d5833a1b2e02782fb09d6407a339c04f1f850ebe184887c833b067417dc04f011a445a0cec04f0f8a013c8998633084a1ddc3c987bd089e19cc939844b020a051c223863b06061c6438983af0bfe0bec36586d5033a078c41784f485f7013c3ec8e331f8604cc11482fa8fb3013c87847c58aba44ca3dec6330846157402791328f630c448794793809e18ec85f478781b61b341d3c3a701791dfe50487bf02011dde0279124863b0c740b147738aba078a340d2870e9506de31984210c66109423d81b708ed17f621285fd017d05ee23d87eb02f6234216dc2db0d011dc624782648dd7166c0684555801e08a42aa43ad875a2f820e9c68f03a6275a2e5c5cb255a0da2173c05f090a0b9a2c6c235001e07ba1eac1e907a912b62c684ac8bdf00443754177804a05da079c0f3129d071e1c981c689bf161c932433189be0cc219bc0ed066d0e862f783a08587008416147658c7a30e23afc64f153504e60768138832b19440ca475789da2d1a052c0ef014913ae07684ea8cf7173c33d47158e3217ec38a403f803604cc01f4753800a09de32482768ea30c4483441959b060ab48ed821d1112065413342cf859e33b415e435386060d4a3a4c01900362962378c5110dbd0d4e12a8352869b0b741a646ad85ea437a2f8c4c11749141e2c9852e891300742834141828243221e6c12d0a5d0e762fd8488858f0b1c378410d873a1ab41e6410b8b9a17c40684035806a2554086810b12951cfe816903709823c321bcc5c106f11c762f48e2f04563892387c6530aba10722d3c6790b4e0342381c42f08210c7618e831901911c062d5847285ef001417b84228663194c2ae863503c6171c1f2859b06610f962ae84dd0ca60f9421146fb84d209b237cc12d0a510f8621784bf174905fe31f83e102fe2f8a379c35d01911b664ab8a1521511b5e159826300da0302366c0db0a3d0f0618883c0838300340e046cb8cae087213bc44304ed1af66ac85ab08fa11ec25c8bc0817f02fc3bf80c08113022400343b187624632356c229046a3eca1adc35b0e6917a670c90bb045a42a21cecdf9073a37ba1cfc769073e17a430d46a985e2186a34dd0b11c5208d488343d58d360f54713469b845208ac722468b92b23a8a1d0c3a10ead)) (q (ReplayFast.packedGroup 6 0x164c09e40a3853625948fd813481431574061407583221d6c29d854f0c221bd4096403f809e02840fc803f15ea0c3201fc7cf0af600740498103007e1fec03a823700c613042178ba4807f02840fc84bd0f9e15ec03a82370126040c03180cb061a028c17a803f0625032e050828d03f1028603a82370af6121406580a10ff5032e2bd8075046e1214051c7cf0af6007403a8237012627fc08140a180ea08dc04981030f9e15ec00e809580c6013c1b58b6d12f5024e049882f150100fe23e801d23421dfc0e0826907d2062401f80c70129024e03a82370f9e15ec00e804f01260c3457a81f9090a017c3c6897b10ca14c4296859310ed024e04987fb097a1f3c114804f018613ac2a28a89126a0c443fc92510225024e0f3857b085e1f3c00e804f10a6212429c870280eb029418d87cf0af60074027863314ae03ac04987fb134a2bd4081815d03f212f425c818b00061df43d291d100ea02840b683128127295c075831b04ae214c3e7857b003a013c051810315ea07e425e818b07ae000c3ef87a5019612e4209854502ce141c0494167905e2a0418d87cf0af600741aa826704ca0a5413489dc819711ec23b859308fa059c03b81ab0e85028e52b80cb097a1f3c2bd801d04ae212442983ed084e03ac18d804f068e000c3be87a523a2465405184130a8a06cc5448af503f2062c03a80a1042602d418491c883671df48e883d723c6088c0d6816d0162082c063810f02620162051c57b06361f3c00e80030f4a0f5c3ef80eb009e12e423d84770b2611f40518af503f1028e0c580a28197295c075831b0f9e15ec00e804f000e12f400f81f9139e0f5c001818b0fbe1e9406584b908f611dc2c9847d0147059c0518076819715ec18d87cf003a03ac0278a81097a1df48e880030fee1e941eb87bf000e007c0fc818b005a095c455866f0c6601d40ef80cb014205b405a8a8903660bfc17a893514b6468407f8339095e0ab4137809d0c521b146dd40a1852a0284499826681d70c341b68a81105e040c18d82571092214c3e7857b003a0e1c3fd80eb09790e1e027842f0bde0fbc23e853108ee2334295436d861a1f3c18d857b003a0da6001877d0fee465440e43678ffe202c40e434786361f3c2bd801d0cc10c6e12b884910a615ec3e7804f0c66029452b806100ba040c0fc89a515ea1fec186842f18e6335c3f7428d809e2bd2075c04f014a13ac0618a571512151407542578f9e20043c7828d1502095c40e830c84af013c57a81f90636017412b431b8f9e15ec00e878c851b0a344178102862713ac544430d9c8e18dc725428d8f9e15ec00e878d00c2095e0528a5683f30c4c76d41e78f1e20043e7882f103a2a020eec01b003a3e920e9c04f003a063e3c0878d10be051e4248b74822b0e9421e40d3868e105a056c0d31162063a055c3cb028d02a6121821c814f029c18d81150f9a478c05583d6814f029c4298413015a02a450140a78f1e1e340538212837b18e43da8627113906de02781bc83431394068419d833a439207bc04f01ed067632390d682cb0a3429440f7a38e1274292847881eb153c294408d809e18d2033c0f7009e001421083db02d6034492c8474809f0234033804f0cbd03ce220854d084503ae0d68061026618c4504408d80ce03ac320808d219203cc03380eb0c8218cc87290e701ee157444e40f381e62a740ce81a103a606dc25c810502ca019c07586411e5e03bc82f88ad00c21ef2079c19d00ce03ac320863321ca439c07b89710aba03d407941d381d6019c31c804f10f50686075864100ce437a0cec19d00ce013c0778a36833b03ac0338641033a019403081a1153a3cba0d0c06701d61904869419d833a053c07580670c8218cc08290e7115a4394477855d01ee03d626c8423025a03d20cec0eb00ce1904319819d1f521e4c872800d0aba299c710419d81d6190403390b082cb03ac0338641009e29320acc4e301a1051e16c851e826b01845f940fb80c222da07bc4411099020e11088890f560f2c192406780ce020a078c4a70805020e07586390106441c07d808d01d618e48a180f122b206fc54e81b722de3d8425c829b00c203dc1b3896481ef03ac31c80f681e303ac31c80f101ef03b481d40f180ca03ac31c83111fc20dbc00c91a10f1609a441387e48107020c0788a4914e6294a078c22b01e203ac31c8641029e03dc0ac8135084e0fd4222844107ee095407683031f0e051c17a8935148a2c9c3fc830d101e2cb4347866882b30234076902a826b18cc211855d01da413207bc0f114e6224c40187f710120f14115893901d618cc00280f7084e0fd421f844508820fdc4f58e7b1fda3fa42ae8125084a142c29440f78c660ef421140f1810603ac31c863d22d603b47f28a732085020e078806780ce04d441780eb0c7a019c04191810ee645fa041c083032a03ce075863301e62bdc0e1849101eb0fdc29440f3882a03cc2fc84b4810703ac31e806706da03ac3198421088a18f4725804f0af606dc075863d0b1a1ffc8ae8f6900c626a2033c067011a3f440418067032a03ac31980f3087e110407a80f7077a109207bc0eb07ee10fc4178415092214a207ac1b709ba1bac23c40f381d6001407b408380ce03ac1fa808d1fa205647f6406781da06740b281f901de03ac2208445028e0fdc1fa86330c7a) (q (ReplayFast.packedGroup 6 0xdb21ffc3ff1c1d136e04a86472145010e21787ef0086212a269c05f1d1d0e365bd8e9486e312fc1174171885e0dc204ac095214905760b8838d068248e4192409582ba421c82f809521464a9c15a804f21023c7c24684c1045e00647cb4095812a12d485144a989520f8a25ac4cb05ed11263af8169026d108e25f87e286e30dc42078531109e14b442f899e812b0254852422f93c628748e04095a14641d40ae908720be007429284db254e20bc02784230892134c24184b5012a2f0425c822f0c11108e953882f09b600743468423007d1126027907d08923c52292d08702ba417c00e865b09b64a9c3e4803f0906420404a8f1e89b702341a344d3a11a41f42698f1a896b3c64224c063031d108e84084d31e3d0d461568635009e0d242ab867d03de483c04183511112112409683250e8a108a228c4c10fdd108e737873882bb05748354413a32a46643ad8211041e0c2414a91f5137e1b7a1c4c0ed08250576851815d20be0234848838908273e5c5398ffc871308ac69e85610c6a027c29e83090af23e5a17bc55d01e6108c57b8425086204b417b8451071105764be815c82e7421c02f81731c290ffe57a8e8e82bb057485243938f1a1cc20b9caf51d2d01a6115842d097e103c0348be51095057629d863502ba190c346873a82bb421c851853b20be14d431a801d0a6e05cc1c983ff02ba007402781d300be22bc25a881716310ffe00e815d20f90e4e3ad908d03a6018c02f8f191d260acc1c986df0986136c7354173803a013c292855b02e60576216815d115d05ce241822b003a41fc37183ff02e609a425a8263052a104a2adc22b212e156c83e4525809e423c846907b090612fc40d8e1303a6017c29245378c6a013c2bd875b0322153c03a858d09860a548488537183d163634f8511025a1cca03ac04f00e915ee8439091213e08ac840855b885a12fc0ae80690ffe46ea29bc01d1016476440b8537210114ee32d90a320be14d431a803f20ea421c02790810a761d6c0e9908700be120c2468e9705662bd436f8e150972206a29dd0870906013c0e9908700be427c74b84bf15ea206c70a4535a146149e050863485fb008c533844505fa1082292caf51d25026e241809a8a1b03b419344b59c222bd47484199896a108a0c6c1990319142e32a809d0c690cb6217832c8307060c502443981da10e225ac4b5084107de0fb841e887316cc3b344138872104a0dec63d03791126068839508922d1a283c42d0a691416326875b1ac61624218443788f22b1421b44f385ea19fa0b0c16100a512ce2c5858700a50b2625b84b30a7e0b2453f44eb8a1a18ba269c42d031112f61889020896b15340fb44af8c1618921c7c38f0251129e142826482cf15040b344a38aca04ba24fc3d30579061e0c385a30a59056623984d302b1125e2888d0e827718f43b28d7502761ad21c4c50f01f1068626a81a082770e2409d43bd88820ef223fc0ed0ab6072c01e40c3809e030a231c0ed239d1016002804f08090f3623b847909a60c4a0b3c65302cd01162a08169079a169c022841c888314fc22083ed0cfa10021dec08b08c60c4c26e83bc85ef194c28686bf0a52013c1f982f688e303b401e43fb8ba60fea040c0231a35011e16c85190102011c07444138dc6104a16ec18b1fa10a365a182dd05190f9632983e50b8d057e27084dd08e2128c186844d055e14a4002858b02bd11d646f926108fd11961e383a90c1d105628a8458874711942ab854d07b6134420a816906260e8a232c5570a9a0f6c231c08b062611ca0dbc1b716f5112e223831301a211d40eb8ce901de0fa221ec5190a26125a201d0351c8204cc7ed43f7804611141fb83ed080633a446e40f18a8214b2013c0270a8203c220bc5411195104e3ba8bf704d5104639c839d0e650fde21f89d5156618cc28689c287eb29fc1ce8a1285b71924221863905b50fb6002804f080d0f7e1ed85410e020f7c20243c5837e0f121f4c0bf01d22e441e58b4a87b71264342410b893e125408582b6878b15741ce43bd88a203421c3d2790b9a32e21c0c28511bd0db6068812d0ab614ba0a3c865028d0d2632b852b0b9614ba11bc64915ee08dc21143478caa1afc2ae85cb0a5509be38e85e904de08d487643399dda00346ef431b8eea1b8413543138b461baa186c49f092a034217fcdff001e3eaa146cb43131a0f4c2ed426f845217a2135c22d0cd1095e1148a34846f112c068420b809e0014064838104d507e6417863483df13ac31a41e780ca018c72d41df819206e40d941db809e16dc50e85d08367037c28f4193898e04d203ec58d00fa25a20aec04f23b2205c0c98410829739843888dce8207040c76d8633177e257c00e8ea28207257c0ed86331db618dc01f815d0366040c7558309043e088c0ef842d1cf624d43fc87ff2332205c0a541df80061fdc76d8637007e05740d981031d560c2431985bc82070c241888edf1d12040c762842d03be476440b878b029713c4207814b08ca3b3a0efc22b0ffe0b8c0f741b39db600fc0d98eab02ba18cc5df868b069106ce0d981db9d8a028476f41b3807e06cc767842d031220d20d9c04f03c23b820c9c54516d20cb20c4c0630be1059e267871282bb3b6c3198bbf1d45044e02787228143013c0504103809e490c0c981da81d703bc0f040cb8a8a) (ReplayFast.packedGroup 6 0x46c79040a786a60784027804d01de356424e80a7071a41c408d9076814f0d4c08583ed03c2013c31a804d0b5603bc6ac847b097211f4104801d178208cc5438751014e151484985290c9a14c484789d910a22592119c35303c2013c31a8d59094211f407780ed0b5601341048b6308ca046c15b82330a5214c44ec8843232a2eec850410b83c2013c0df823102150fb60f0804f009a03bc076820908b6046c841435381d60d4c02685ab09460fb478944a3809a0d4c2b284bd094515962d58e8f07db078408cc47b08f2178c24c83ed023214a225ec01500b6078430184df20ed128e0268e97002a016c0f0804f210222dc118860d21250d4e075801d07ce01341a981e10b96137c74c805b1e410d4e00e804d0b56078423d8479009e11f4840860d0c6a106c294853113b22124332909085970b2c53f42df89ce1b5c952427f905a29620dcd1b3019206e413f428d809a3c9c0df90bd0536053c41e83b90612400c86086530aca18d438d804f2476128a13ec27d037e08c4870427da19647fc863426f80ba018472e40dd833a0cea026c209029e013420584bd04de0e2c31385ab03c23564106869106760014232828d0cb2153c29483990b12162c259870d0eba09541a983b7019206e406e827d05bd11962d5820d0c3e16a423283988967036c25945a98c2e191c3a6839887170e2c23b847b0b52075a1c5c4e50342075c1c5426f897a01342d581e101ee11ec02784b904de007400c876d1dda028c2fe8fc484df078402780050b562b1423d80ed1ab203dc2ff86090c22102c10485bd0b8237947b191ff09ee185c20a808782c2021c13746098b5624fc23d84b903c203b407b806101f6172c4f19127203a15140e386088bff16ac23d81e1009e2b142058b6309ee17fc1cc46119e7e3c045398eec8c1f0cec57a460ba3b20d9a304c3cf224517f68ff8fc08b0700743dc44bd809a12f42fe840b0412182430585ab03c235643488d75067612642f185830cb1182e30586098c1e18240f080ed0c2229cc76a46119d0a16f4740460f9dbe15ec08d460b83c200142d58d59057e12640d0847a8c1339c42de8e768bfb013400a805d0c06013402e8015116e17f42e591248bfb12f4026840b0bfa16ac0f08d5908f62b1402780ed096e139408d861f0acd17f602e80150c6e046c2d58d5908f611f425c85c7226517a68ff8fe2897b013425e86090bd217f400480191cee183c449860b1015183e53d80068bfb17f473088af0c1747642d345fd9b3617f2304c05d002a180e3c685fd90a6169e0f0804f0b4d17a63018639023639943018639023601842fe800f0bd2375a301c05d002a18e42fec78d10a6169e2d58d590bc60caa25ec5a71e86169c02684bd1d6e005435588af224e137c0f044bd8b4e12f42d581e108f6013c07684b916c63a040518eb4897b08242d3804d029e17ec7e281e105ea062c076850d139e0c0c25e8a628bf7191c2f8c33b03c117a61ba89bb0bc7124c2e9849b0b560b222e6c5fb14fd170600e84f1885e13c41b34041803a08a43f7842f0081169e00e804d0b4e16f42e085cb8b56356423d847d11c9171e470897a8b8301740308e608b7b00743e345a787ce013420585ab03c211ec562804f16c616f226fc5ab0816013c562847b23fe156427b42cf8c9a104a137c2cf04c507963238645229d045e011811683bf409c0f68f02815b02b436e41cf83be06e492240f980c21d62026c5a7009a35642d5847b158a03e420d84dd07f614a20b2d1e7078a155c2a6830c81f311f4329864f021616ac3b38209064e32e4324814f08f62b1420d84dd0a52073c29885710a86162c164815f04aa180c07c901f029709bc08340f992f603e402e86070295042e2d581e50732083423c8617059503e6030897a809b16ac10480f9021607841cc8479000a11ec24e81410d9e17fc88b8659009a137a085c5ab03c23564562810b1aea1264164816507d9042e0f08d59028216ac23d800501f2082408586590da61b3c39984370d5e098a2c1ca7f09bf1c2c294410b8b5611ec6ac8559222e0134294870b0a9e1ccc0858436809b11f4298857109be13ac2c5804d044608ac11480571c6d15662ac83a98cda14a207cc5ab0c8e191407c8399041a11e423d85ff05971d341e383a92429093e07681e081f316ac12781e1000a356423d8ac51aea0afc24c80f914fd093e32385ab041217040f0847901da1434181847b158a050427285670c3e12dc16585290232160c127805d1d8d093e32286472366104435786a304c61a240dc8223049e180c8d242cb88f613940a782cb0b1626c40b786052055159e27585670df1170632285ab08f62b142dec4f70c2e19b42fc86f88b671b3c39943f5845226a43c443c5876a479c2d586bf0aae0fd42ea8739078a1cca0acc3fd0a8205622d3c6350af7013c0f0456f803a19d22add0690caa424a29ed05d0c9e415a29bc05f1d310ffe832865520ed0e262c98766812b025429b8173a10e025482f84db2146194c326853d21020e240b9438d9f1e29cc30941738456421c1ff8f97126a1b543fc805f232a083c14a826304d20e3484384bf0ade05ca1ffc22b20e63e3c25f89350daa1fe402f919916420ffa29ed08100d2427a29dc13109e5136e26d90908a6f428c32a906a8a6b11f421384048a4b03b45bd436d81da))))) (q (q (q (ReplayFast.packedGroup 6 0x544039833703be01943c587ff126a09d6776818f1de9077e77887791e0904be08d8f4e80d7010403580191bb20064020827f00323bba035c041009a01ac6f18de100ca04bc3aa81df1aaa376a0efc2751bd504be6f180651bc605440398ddf031e379a035c041025e077c13e8f4d00ca00e403583539ec608ac6aa8f0a84fb05447a641df8082077c79e806b1e89077e0ef8041025e3d340358af506a609f417a814f0ece157c2d2852b071e14c409881551cc208ac279435380823d3413fc06b1df509f67b18a731e19077e097806500823d34039818f1ed104be020804d1e920104026806b1eb10106097804103bb00640078dfc829700f4295404182960104097806104fa01841b480610efa46540ee88930daa37d46f682751bfd077671b8e4904ea15740ef852b0a0a39120a5c041025e018402683530efa052c15b827f04520b3c3c581dc86a701843be878b056e46543ff827f045224d47e48fd504ea224c7bf427f9c7e1b546fb41ff87ea07fc71f4041825e0184026827f04fa01843be91950f3e366c429865b06a62d8c54880411c810d4e030877d232a1e7c6cd8853078a39041fa80411282447213fc65b025e018402683ed04fe05441a98b63071a00fc0c7913286a7054419b864900e60dd40308353031e4084051912e86a701841b980a322f509fe030827f257a19144be814113b638b40c78e3884ff01846cd886506a609fc2a28561051a38141fa902887db01841eb91e3227a0cdc0a883ed071a40dc0d683110806043a1f6c1510c920dd41e2ce4307ea458a1c6c55d0b62163c29543758aba1afc2d8852b0c4e12445d643739c120fd482043539c7a0fd48a7427f8a5e164c2f9914c83cb1d6c32686f10985077e03081df06a504be0978019002a2bd473d40a3898a028a097c12f00c201340f2827d00c21df48ca827f06e601ac8a188930daa3df20efc0610efa46546cd886512ca17cc0ef85930d7d0dce030877d232a0d4c1b988930daa3e221b9d14522e240f4327828d0a8a16e21a9c77d232a07fc4b2903c84ff01846cd83d70f7e219457a827f0ac234f404f852f0a62164c2f9806b1f9e28bc761427f84fe0dcc36a8fd306a63faa1b9d14522e20d4e32781ee84ff07fc2f9838922890796030827d0cb601840f2827f00d6046c4a09117031e00fa13fc06104fe0d4c1468545081a45421a9d049257a1bbc822818f204109fe030877d232a259482641e5829e0cdc57a81e50ac234f44a0835283cb01843c087a71b36219413f81e51fa63b1c918919f229509fe26285691d8e11f42428375223104be026838b00c20f5c3be878b104a46541c6812f02960adc1b983990c9a104c1158fd5205e0bd4188827f05d10e66819889322ad0dce04f81dc856f456c36a8fdc825f01840979165023640d418881db06e609fe1aa827e825f0e3403083d70f7e2bd409782b70ac21e2c3ff9163257a3f6c17a81f11da209cc8af42b7829e14ac29785310b4a0e6437782b70be904be030877d23a2131c097438d80c21df48ca838d078a1bb403583dba04a224c89c43c5871a018457a83c5013e0f3c32981ee879f44ec0ff9138878b01841eb87bf021244fc2af81ef0a56193c29883999d9a28bc7ec438d871a0e648129037078302843064399851a1514206913c871b01841eb87bf020a0cdc7e48af505ea3af4598853109ae14aa1c5c0191fb5027e2b08d3d013e358a1a9c5f50cda0ade4a8838e825f0a6c41c812e84ff1df48d0919504d21f54109427d898208ba097c061098e278c07c8545061204ba035c6bf0aba154c035852a80eb01d48ff426f898e028a0ded1ff113a17dc0de42338eb628fc39a85cf0e9d083631e840083bb22bc8ab414b80c21df48e884c705360f3c0ff80f913c602d40a5902e833b18e4200414b86121792084c1ff22b5025e03280611545013602685ab012e042c0f0847901de127408481dd20ae3e2c82a801b01b9042604b81e1009a013c31a819d0cb616ac23c849d01de03b4002810b04120e2c34886590a9e14a41cc84b30b16042438682551556083406e814b200508368028f9f216e0f0470d41dd812e078402785ab08f612e423c849d01da0134137804d012e07842d58233009e18d40ce847b0972083400d81dd07863ba421d8fa723fe3eaa119c5ab012e11ec25c8479093a0784076804f009a08cc06e826f9e4e400c05190bd23fe4302119c09703c2013c2d5847b097203b4085804d1e524014051827c812f16ac04b81e1023232e4026827f2192037485f4097809a09bc119804d03c2013c0778097023218d47468f1120aa0c4406e883d0a7908ce026823304df0adc13f423384660134137878d10a6169c119804d03c2137c06e90c0846708cc15bc1e1023316ac08c4233809a16ac137827f000621040f0804f01da356423d863508fa08cc1f885310a52151420d8f29200a0a3618885b6846701341378e9f051a42da07ac5f9083613da06ec6bd01b903ae0df860d00e6013c1e240a7801621e2026c0eb014e078402786350b5611ec2728cb90d222b146ac804d04120adc119865906a60fec07a83da86a70e3483842338466078215bc0a70b5632e402681e101da082400e823308b61af48484233809e046c85140a7809a0d4c2d581e11ab211ec02780ef08fa127425c810b014e3c5478987e31e32) (ReplayFast.packedGroup 6 0x3bc188810503fe013c08d8b631fd20adc4058213052a39f41588dfe856f476443180d884df006400e804f02363f12113c0190bb107fe0ff8105000a089c3a98df51ce626ec22b8130844f013c3068fb883ff01e43a981fe825f01ac067804d04de089c09780b2844f09bc035804f0236033c0268311044e02545ee8c89052a09a4109859905ea177a113c311009e046c03284ff077235543be878b10a622ac113822524a20764049863505ea0bc43228feb097e0e4c8c9829923822e9428085e10a8e165430d839f0ede1b0a097c04f0236019400187bb0bb20bd4541827d01da2d8c097427d80ca1e344558853097e0e4c8c991c1174a14042f085950ada152c3b787690d8509be035804d016601ac067806504de0bd413e83b9052a09fe65891a084fb013c08d860d01da40b2137c04f0236013c3068fd283ff1db403c805500e617220d8c04f036104c625982c081b312fc5c18535081d033e035804f009a0b3a059c0ef0129024e3ff880b104e0364174406b811248a402680950126472c0a8806b0c72046c5b191cb016601941b8878b06ce3942059c639023601348e580b300ba04c2059c78b06ce3902035c06b00ca1e2c1b380b280d718e40354093809a025401681ff0126033c032837100ca09bc17a91a104d2098c159912c84df196c7e0886b16c5033e32d8a9102364482049c1ff009a025401680cf00ca0dc4032818f0cb6024c5b1811b2309033e020826f1c8101061b380cf102e0102137caf504de0174767426f84de3f6c17a91a104fa09cc767427d8cb6024c08d915e84df18dc16741ff809a0254016826f00ca07fc13e86490c6a09fc1b48e3284ff019432d818f012509f60ff804d012a09bc03283691c7507fe01681ff222e00b40ff804d012a09bc57a89cf04fa12c40a083031d8a121416e8a6884fb18dc08d915084ef1e34432848510ee2dc44bd426f809a44f400385dd22c907fe324856b03e6113c20684d90332157409b859d0baa1042098cb7b1da103661aa826504ce09a414a82e103e1033e3058702805b0134016809501de014a05ac06300b63ac2059c639023638f2058c4c50b264702043c75b153e08ca029c04d005a022404a402d809a00b4027808701da03640598019016a3be40078019003a00040278005098207fc1158277062206b405188931016476406787cb243a02c45678427018e04c40298dff23fe37ea0ffc04f052e028c0efc5e91fbd02d600c827d1efe3f748ff826e8167013c00280b300ca1e2c4058827016a09fc45b82f51e0e03ee18882c6816b03ec0c4842700ca1df49288209016a042418881ad1aaa043c11182290262015c1ea91ff1c91042681c91ff207902ce059827c81b300b4043804d01b200647ed8ef9009e07fc05186351fd247fc3278fd281b303b406c827d00ca04241158d551e06056c78641099e96056c7b140d981b203ec02780b50212077a13bc04f0eda09dc0d8c1b123fe176213bc04f17d20e4440541ff80f2056c2ec41dfa28245c40adc04f046104268ff9203228902ce027800500c202cc08491ff056d02ce030878123f207fc55384c70536088c5d2890b0165036602780d9021247fc901913e821303ec8ab40d980c21aec0848231079d021e016804f000a08240768b63065a036400e80150032003c7f4815b1cb23bb46ec82bf08ae021c202415b8146077a06cc0d9065a00b40278b6301da09dc7b780ed009e2d8c13b806500061eec3c588270f1a214c25f839323262e948e085010a8a15b42c985970b2a14a4298833706223be417a815b05d10cde6308c5d0a9509de032878b104e196c05a812f0f220c4414a8fe905ea1f04174412f809e046c82440d9865a00b40278b6301da036400e8019025e09dc0518eef0ea63bb213bc0051f8209dc7e7412f800a3dec13b807881b3013c06c860d025d0366032804f16c603b432d8881104e02d406c83111fd20bd4163c2e906aa0eec1dc40d98c1a40a205ac0650f0247e43c68865110222a414d84c507ea2a9c04f80b501661b1436382250742140c471879510ae03640cd82c684df09bc7ec432d809a00b402782cf823645920efc04f0236176204fc4c50ad101ae08d913e808315145b4832c805b077c032802d001e0da2016c041013e0104035802d009a0cdc13e806506e21e2c3be880b04fe0d4c1b982cf04563d821b9cf0914e63d7a19bc041005a077c0328371066e063c1c6864712fa3d0a19bc3370c8e48c47b44275809a3d5a035c04100d6027e00c8ef880d70104026802d06e601ac032840b06e209d41ba8561013e06f47b7409f813e3d021bacefb0daa3d8a1b6c53f06d909d6032802d00821e34424837104ea0dd469e85610a6206441f7842d1ebd0dd602080650f161ffc30385091ec509d60c783e71eba09d4115866080d73bc46f18f5100d61b521b9c02d0082077c0328373002a006472c8af51bb10dce1b88375071a34f42b0852f0b3a3dbc3778372871b3dbc3778f4486eb0f9c1b8818f066e191c69e8561246214bc7b3859d06e7358c3928542866f3dbc95e8f6a80d72bd404b402d80820134016806a83bf01340208f56805b3d340078229005a053c0ef80fd04fa01943c587ff101624d413fcee511263bca13ecef11e0a29cc7a840fd8ece157c2d2852b071e00f496883c901f9077e7a6800f0452)) (q (ReplayFast.packedGroup 6 0x59a11bc2372315024e0158257005a3cbc097809282e7018c262845481631ab47d340938056024c12b802d00c605cc80690e101621d9a0b9c02b0126095c0168063054e4382049c2570c9e00ac01680930c6a028479840938056024c12b802d051a193c0f7900d08c205ca146c55d034d05ce04481730562151414642b18c9e0ac2049c25702a200ac01690bf04ae01cc031802b0c9e07bc01682e10056193c12b863503de11840a88063059a1514146817305da024a17bd133030a45fa176c06303090b860c2900885bb41448c482a785360ee212bc2dd0ca6462a11bc0a123fd08d630f86170a9a08da0d8c0c9054e02a207ec235010900ae23080fd05c200ac2ae8257014247fc176402b81fa0b8401581b11ee6195c5df9173062a0bdc017818d0446109c8bf8881112e27ac8c243158cae04dc17bc2f700c6061489942f78cae2efc8bf41b181fa0b8401581b085e344bc0c2917a836306c47b941378c6a1d7c02780c302d204da049cbab012614c43db81028363195c0f78461011218d404a81b10186151482685b70612483c14a816d098a46120d8c6570c6a06c4061804f06a2112432140939756024c38442ed8cae482c57b84f509220ea2170c0fd0cae0b76293918a85b7185c27a42458cae07bc82841a7a3fe1414027852a82cf157432981670b2614a49568541099e10c20b3c78d10ca15748e0846d097211f438788910882069c0b340fd825e444201cc55f01da00e45af80fc8213096c2ee810924821924120821d075618ec1228325067e0d146808285055a1602015c02b05af18ec30642cf804a346a015c02b07820b3a147c28f0a861be2167c2cf0cb6118404484db05ae054489942d780ca19243a042cf80e61924293917e859b1924158c635009e16e20b2c1bf02c90a663208474852f14fc1ef427f837e0f920acc53f02b109f632982f68277126c09d40ab859a02aa033c65300cd053632a814c84af195c25a42498c3a0ce20b4c53f02d1089e30b84ac844b044c3d741ff809e342a0f3c01d1059077e02f81e68067013c01941b1809e19f2069c2cd01a500b60f4802c833f0cbc354414d879218aa098c01107c103ee324834f05b6281c1ec87288057444c230802b0996065407d402b88c200ac04a8195029a192423081311eed061602a818e829b19242309231029a04c62ae897115ee04c20a6c649226e366c16b9182826312442ac84f4805717b432480ef068e001c0848245069248c42ab85e7005604c40a6402b81a2024c015414d888e3634288814d0d120aa41d88249062a032207dc65701f504c63948a43049215ca092c2f51fdd04262af8649087103ee4ca89bd0aae13d4288834e812703bc30a819f0b3e061203cc42d0fad0126327812509da1d5c15986db0182098c28d804900fe3682035c4d9138501060028130805b00b4020806b00323f82016c04d00820e2c02080091a36010400480070082003c00c8015003a0024000802d009e03b40498f7b14f6089c6f683b701b607fc20b815b0bb617246a881b100f209a423e82b70167227c93a4093805a010402680ed0032005400e8009000201ac449880b1006226c0ee8093081602cc73883b701b6176c14587db0582033e20a878308b102ce07682b71cf60edc0e783c90d9a0acc7f4409381263ee40ad8fc4812739ec076804f076e036c0ff8417039e176c6a883c904d211f436682b31fd249d47f3815b1f9901f6213898880830224016807d00d6013407d809502123f5405982f501260c24188902f22b6077c3df83d700ba3b2c0678b7b0082446a049c2f50af2024c114805d019d02ce059913882130014076902f1faa0c4417a8579045238fc049805d1d960edc06d81cf0bb60f2413486cd052a14ca07dc08901f601f4035802d009a0254032878b00061eec084837106de095c81d8093061208947ef81df22e10896159827e83bf158469e812b0a6220ca049c78b01250426032878b01f601f4035804f01da077c12b8cd304fa04220efc06501f61e34432885300fa01ac17a82ed05e20cd46528297077235540ef8225097e0a648c980d923722e942a385491f7a1654214861a84af0c4404940fb81f60226077808881f701f4035802d009a0254032878b00061ffc3dd82cf05ea03ec07682dd0abe17142958531057e2cc4893825705610b7617a80fb01da000c3dd91451a7a14c45988ebf15ea276c71b42cf9f9604bc7f140fb81f6409c81e812f82b6171207dc78b104e03ea059c5c522b501f6167812f00fa02cc0268089012a22dc2338b7b15ea3eec0208df6859f04bc03e80b3009a3f242e28fdc81bf037c05e407d81660b74026812f059e08ac49a87f923320bd42bc830905c2151426b856100fa13ec72191cb22410b86295812b0a6214ea167c04d206902ce16e804d016604bc41d40b385ba01ac016804d05c202cc11589350ff2203c8ca87ff009e00140a780ed206e056c8ff83db0732083c4bc82951d062f8c16790311c0e10cc41842e1809a02cc03286d485bb0134539812f1fb50b3e1db80db039e176c1e482690d2e147a163c4850e790afe3b3859d0abe1a1c1b642b19c922bd476b41df809e077a137c80b112e0c6a0ffc28b095104be02688b70ac6019404a40cf9d962bd471f406b805a01ac02780cf023604bc000801d002a0064007822704de) (q (ReplayFast.packedGroup 6 0x2bfc0f98557089502be00b82768117009c270808b015e32e40db85a307d102ae032881280df02ac58b406788ee32e45e184950b460c4c1f4854d0e55015601384e100dd014e00b8902806f06640b4819d094a03ea015d16922ee3b8c1738e56804f009c01b8054804f3dcc02a802700ce0e8c1de849d0096462a013c02700aa00dc02990a7014a0152013c055006e009c0a7802b0abe03b43b387230d92166c1c78951024100ae0298055037e00ac8c440a184c609941d2849f091d00ae050802b00a64454828831101f2006c7f840a1a26e014e02a8027021616ac0f08d5908f62ffc02782530c6a12dc20d85d30a5100ae02a81bf0162462c2ee855d0ca601540df802704b625c40e180a1086a2bdc161822708bd009e0158053004e019c041c04d2315009e0418053005600b40138067231502be1de83a30116008c222841f0186101c26e83fa804f014c013812f013f00b48b44083804e04bc86a4053805601541d183bd093a014c025911500cf0e8c1de849d00961264045827f00ce1c3c1f9818680ab009c097916480a7070c90584dd02d5012e08c91e6808b016c769403599023b4a015c02b0c9e023401580270b8a06fc8b2402b805600d42ee8005008a07848c44045806a1774015802722c500ae01580350bba001402281e11eed011601580350bba009c7ac402b806a00ac00280450bba07848744045804e177486a402b805600d40028053008900ae01a805500561774002804a805700d4002805503c200ac2ee824480ab00ac01a85dd004e440401a85dd004e195c0f79036805700d42ee8005004e00ac880804b83c24452015c035005601162ee918a80571774002802703c20d242a2802b01120252015c657001201840d68d9b005616dc3be88490972132425d8309061e47449288d8d0ae608848908d971b260444213822300960a541f78c73234a390c05785bf0aee03340cf40378ca6023401b4035808a00d402a90e31e66430c85a829b000e03bc0768fad20c6403c00d897280ab00d48c38045006a001c04180ed1e8e3cec77e8f0f00aa29cc7b68f6506ee3dda041c007008a00d407680ef0106007402a9113013e400482381ed20a20ddc81f409f81de0c4407c90a4810743d481190791f8e0a6c0308019077100de329855d0d7e0cc429585a308ee10745d68126806b020c01b804d0b5603ac3b380b1013e013c077847b17fe356431a8231039a137407a850d0a520c0c2b884eb0592068c2c5815f203209540838605006a0434345818b0901027e01b85ab076a479c35f809e816316ac91180a1009e078c1da809f8aae1044168816509a211ca041c10b006f001c022815b004e020c077809501620184076809f0f16202c027860d006e03444b290ac81a300b488040b184ea3cd204fd007005a404a041c6d9005a3e8400d90b8808b001c01cc04f244500de87e839921a100ae2db88a302d9009e2308257004e00e4015815104f900ae015861d04ae009c32981ef006e1184158828d04920b3404f8045054e028c7e0800d1c6101162ae8653021225c457b82db253900e62ae86530aa602845338af7084a47fc147402784ae0b740b9802b04ae0b740138093007200ac0048461088a0fdc29f8161087a00e407283d905b22cec3cc402785ba009c017c64104a1009e12b82dd005e009c022864f026d0116015816708c2002468d809505fe00640068e1f0146385a013c25705ba00e4017832708c200ac00480271a360c0c0e68095008a0c444fd8019216501160228083005a3cba041ceeb00323c92022c1ad159a011401680a3016101167da8019216100be12b82dd0072054401580090cae0114018813701e6346c0418641005e063420b823b047a10fc09680d10cf2155c10584cf078e39bc3a787368107195c230809501060a540b381ad04e2388c00c8dfe84e30004007800d1f4e3e8c1388fa485bb00ac16e82f100360efa178c02b05ba0bb675c80131f890b76015800905ba00ac170c2e1003a006c7d542e1a18200647e242dd84a2013c00342cd8c3a383c0068f8e85631874701800d1ef50a9e30e8e25001a3eba146c583155508de00e801b1dd1079e410874903ce39c2022c4450056002423086570386363407982fd0aae013c0b08513008a13d401383f682cf059c6ee80191bb1059e007800d1dd104160828e35002e375a082c00b00223ae2049c0931bae004c6ff40938016003473e40278c9e11140798421004e0e52015c105046e00dc230802b00ca1232015c1050126059c082878d0ca6024c5df802b02b63da40a38f42846f00ac7ba41059ee600ae097802a813f047c146402b805608dc04f809300c604148c282cd2099041615883b8813f0414153809f02e700e4826409f805608dc15380630f1a0bc44328173013e41142419020854f08dc0158881101625948c242378126193c31a8641177e018c17b41058056041411b82a70ca607bc2ae904b0536131403188810eb222a41d742cd87120a6c2f987a910ba06ac8ca89b908c505ce031878123f21d640b983090356118a153c2a7046e1d9c2c980630f1a21942f99188854f0a9c11bc1050c9e07bc8274105820a08dc01580930ca60b3403183110eb2059c89842cd80c606145df806306221d648be4105846e0412158c29510d1041608282a780c60b7401541678996) (ReplayFast.packedGroup 6 0x1b4090828d009e0574020804708c20254032810701fa0592090c04f000a009c20484050a7e147422e40fd8efa1e7c09090491fd644bc07e9170824312fc0988120820f44ac8bd81311c99030600c800f1bfd0166023846123160164013815f22a10166155826706ba098c8f0800704f2022401382430432041c3bd8dab0a3e01640604107a3962bd4155826706ba20bc31a87c904f2022408380e50a3e1674397834d10321ac20afc04708c2462c044809504f20104032815e82cb3944724815b1c69057e8c28e53097e003c1174123801e3802023c12322ca462c2d58d5908f6139402382ab04ce098c1ae86af0d6d05763288634824745940138047018a03b48c585ab1ab211ec56284e50ace187c16540c583c2462a023c0c5008d037e121821901be1e1c0ae829281bf0c5c09180df0191057615281b282b7120c21141438ca200c40a14151a4ea31e45c14149897e066a0a1c75b128222ea09dc74706b504e624285ee826f212441b412f8ca200c2095c015003239ca094c015003239fa062c2b90ca2493434884e7018a05e475283ac821b0aac28f83f911fe04343f54047808e001a05ec2ab0fd636ac28980bc824f07443f540df854a037a028c0db003e0142023c65109ce0ae495280c1008e087205ec0bd07f203a44f88218824321e4893411d8d760332088ca1f0a51043630c81d081b303b406c40d181da0342066c0410177009c86440a381760602045c027021501f62c487128083437c04583e721ce02240668461097e025402080090036043407683c303ce18741db81110db2028c188823701b6073c2ed83c90516147c3ed829500fa0b02088c04f254e3eaa086c08b21ce033402080170c3a2bd451540418112118404a8065097e0f9c205810d01da0cec098811123822e944f1877d0f02164c2ca8597085210ac2168545232a217c2948b83090a109c08e90e52162191c1cb8ea100822594796411d9986331c2a54111809e4a9c325867521b104360448461012a03ae0328370819b439c04583e7019a006c0868fa1009a03ac7d5410d803607847d040cda1ce022c06680dd21a5033687381e121a5022e04590e7217e044408680ed009e022405b8095019a4394797900b254e028c85840cd8002043415b880b01da43947d4900b056a004c00690b11d463884188821304220a5411180cc82233ea400691cb1c41022e87390bf0112022c086c0b721a503de28a8a74811702dc04a8065097e022a05bc1e101ee0462045c0b7045d01ce6ba83290936022c2cd80730a7e114c106410b81de16b44f28ac5240213da054c3b70436099c1ae80a880b3072c08e84ef0a1e0162084c2950641041e46882ab06ba1f0c0dc4105a5b20a4c13383cb06c103ee0098fac81f304ec24b84f681e70f1c1e982bd23c103ae02780dd254e1b62072c52f0a5a10442ea870881b3158429740d18caa0c7c2b084e88187192c91840b780ca02c63c6885310ca0362055c49b1ab1027e396922d0c2e0eca049c05d05f5023e18683cc811704ec24b8cdc80df131c42a400b80ba002c037407383420c3423b406f845a10cc3c68ba50f0a2264360826a80ab0d5c12f403d8042036c14881eb07c6023c2558383034900ae12c8200804f095c013802b01da17142af813900aa14ac29882bf007a448403780930bea2544095830922b2060c721406f805603b42e2803d0abe0d2402a9100807b00ac076806f0abe2c545af85c500e601bc01580ed162a00f40038009013d01be045802d005603b42e290e4807b00ac07680270abe14ac15f852f0b262d7c2e280ab162a1c8c03785f5007a161c0d5841f097202ec237826710c228ec83b40ab804e00ac2af80ed0b8a0d2429582bf21e600b485f409f805603b42af852b0a6214bc2c985c512063b7a049c027005603b42af852b057e0d242e285f50aa2050c2268129083e072405b832306820162045c02b0abe03b41a485c5222100ae097802a810b062c0e0406f80ca134a033cb15009e094201bc0e1017d00ae0688037209a019c188802b02fe129c142863f048e0d54131860d0012008401482950772084c411880b05d61e8c100822300de456c7ee9121010a390a037c09f00be3b8a015c2d700ce459401382090056030c8c5806f0126027a015c0670412009c045806f020a00ac04fc027011201cc1dc829504ce0d7428f82f90c3213640b780c480df0b3c0128b150506013c101806f040d022e01380210e46346c027808b00e6009c0108d1b0e46013c04582f705da06a44e0408b80420a0c06d862280cf019c045407380ca14da01bc0d1006e01cc07980eb009300b4872403781a202ac0588027009200dc170809f004e012401b80e5231502ae0558055231502ae06880ab01e7403401690508157034407980c3231600b486a8089005a025471190d901563eaa079c0f3013f027c86a402b805644da079c2e101ca03ae8bb90e914e63fc2072c089005a025486e90c100ca0612045c02709c2269493c8cb9070e022a068c02701a24442045c5a30c66029405f82510116146425b40cd95ea007c06d80ef019a0522033c02709c2279403340d18cae0572066c3c90a3d030e8e5804f004e11148e589d50a8214fc29181f6806f009c11a8649006d01ae7da82f5216100de0358443132a00dc4de40b1804e08d432484e10fce)))) (q (q (ReplayFast.packedGroup 6 0x26c01c801500de00ec30e80410496207a01dc0410186194419d803b012a16bc05490e480770104061815d0ca20cec0308d9b10ca02e404e80a90b2600ec80385d106aa021c15682608173018405a818f21b902d632d8a8a81531d6c0aa852c804700e400a809b004601bc2eb804102ba194419d80df00c2366c040805b031e433a04dc023002a42fa037c039002a010432885f080b7212442983048047008c00a90e6806b03ec753402380720054020865121ca04bc377833b0eb6069c07e854521a604f42c980f114fd0056011801900de00547f78fed0caa02a200ac019002a39ea011c023006a3dd2011c195011200d409d803900460254037803506762bd404b833b0255008e01c8023016900d601c805b0ca200d403184c1013500d601a805b00de4af432886bb01721a3401c91650c6a03048b381070102018404a405b817200d401c802300de016c03184c123820dac0c485930a8a109c297804f03fe02f421686350caa45ca05ec5450a5e013c31a86552265016e01c911f017a018402d80951902022476940bd8d1a1e340408853021618d205cc195017a00d401c8023081605d405a808b02be1e3446c80b88123038c04840bd8072008c89a80b5881616ac07a85f081370cec11740818f1a2124027803f085a14e44434035816a00d40408039013610b40c4915c813700fc95386350c9645b201ac08100de00e405a80bd01360184031805b006a025204dc78d10ca026c8b340bd811202540308d9b10a6219404d8195017a042e32a864b22c62dfc8ad40bd86762bd48b088d50a8a14ac29886771d9d02d6040806f0072102c0ca810b016a018402d80bd214e3a6c32a860e817b082435e85f10c96156a05ac19500721e3446c80b501731eb405c8fee816b02f42f84081804644a401c806f004602d40408195022e447c26091c106d6164c2a2852f009e4a9c7e241178f1a21943c588a905ea04848d08117003e106413492a704c644bc8908295098e2c2208bceb11d6a3ae40368370816b008c03780390816065408580b505ea3f1c0758fc4816b06541048121016a2bd4076833b0caa0ffc8978945204102d675c80eb1d75020603080b519020252038c4870ec1012e2a085ab0096173414b402380e2008c35d8f751ee605140a1402380e201bc011808108c200e404a806501623dba011c06f00e200e401181351ead01c601c80710982018c23081170296025208bc7610c020dac0c4847d0b26151421384050a5d01c60ca807100de053408b916480e301bc03880230da200e40408135012a102c1ee916522b245740a091610caa142c371833b206a12bc49b4135816e001c09a918a82bf018402d8e9a82b30bd4090406f83ba01ba0a6c655006104d632a833a80df04d40a6806e82ab19742ea8a7e829b02247ba4135807204d403784c100c6052e077822e826b04d4037808922cd050626384c122c104d6052806e8243016c53040eb8caa17c2060d161223e04bc8ae40b181620dc2037c0c100de0064091406f81823fbc0ca80c100de3dd403090a480df03047ba80c1007202e432a864b214e46248bb8e57086601ba060c03901d6002420c92a7018103ae0ca8121007204d477b8ee701d6195477d40eb8be20cec0758ef0826b048401c8135027719547b941358be2025405c80651ead02e617a83d7104a02e2095cf5706e23dba090c195025604841278094824304ac01c80610242093c0768fdb06e23fa2090c039025604d432a82f500c24684134824f01da04842a2814b0a5e4abc2f582608243366c42980611106048209acbe70ffe04ea095c039025604d404a840b016e16ac07ac47b158a13dc07a83a8826b04ac01c80df8676037a095c03900c2050432a864b02560bd4325865517ce209c3ff8061126a46841118269029a055409a829504321f4c1304155881640f4706873f10f104d6030877d23a21e4409a84c722c5053603082f5234209a43be91d104c60a5405b80bd2042064c8974141829a00e42f88061067605548d28223043a0a540a0415585c60b947c381db0c6905060a08fe8829b0bd45f3882700c202e20a0c06106e2131c0b690348173468405c91a482770bd449a81f1044609a4183821d043e46b414f412b9fc63fac6ff84c710f1048646a9162807300e408ec02722a504461be8720820f19443ad814d0276090c5a481b081fb05742d58159076902f62d58d5908f62b1423e80f5022100e605e8039009e4a9c8a840bd817a02ea070c11d1f4d02f601380bd2396037c4fb81411e9a018471d8719228502f60f0911701c23f4489e82f5017a0a341048e3b0e32063c01f8635254e1eca070c1e101c2037c57a809702563abc75e818f02064a9c76340e181be07840a08fd1222e44f47a681550a6214b42c9833d2056142c8a840df8112078404a40bd804e018c03280891e2901b632a808c80b30ad4023c02722a2011c8c58059009e0574020806d01be118407780ed000a009c05e80c30556099c8d9835d039e147c121921101c20d0c0ea861702de13bc3f540bda316016403680ef0179037e06f80191fd9037e23080ef012a0194027815d0162461205ec2ab04ce4784131835d01bd01b602c80ed01de462c155826704c60d7428f82d500da2f8c07480bd0c3205ba036c05923161f2415580ed01de099c1ae851f04c6) (q (ReplayFast.packedGroup 6 0x444203bc5bb091609cc44f869c80af0aec1d3404b8002020a01ed1ff009e026a01acd3d0ac2036423f8471038a2ee2019c1290069002e012812f1a36036c01e87db019e0582000c0270002002c7e8802508320942005c00100163f42015cd590b5618d423d8ac5086e1ce405885290e661b3c385839c8017002c019800100160824015804b1fdd00ae104825300560ddc062404b813a024a019c0010052012c7f7400b80023f6c73d8fd100be002c320863b1f860b1c7f0400b80023f447ed800b00023f0c73d805f058e3fb408f8fe08017002c0008fd100023f6c02b8fe1006602ec7f24033800239ec02f80011fde18d47f6864d00663fa2005c0011fb639ec02f8fd11bfa002c32081391f85002e0008dfd1fa239ec7f780890c6a3fb408f8f970c9a3f840058fe88003019c013807b0c76000408f80a7050a094c09d826304ca078414a83a500ee0d8438382010446083c4058edf12f2428a03dc001041201ec015c28504ca098c129863f03c200ac03b80870ee24a543b140778146022a015c25303c20a1431f8077011e00ac30f89e50512198c94a86b280f7000403d83e7010216ac0f08d5908f62b1421b80b10a521ccc04685f9250e035a040c00100f6454c770812b0f2e45d409b918080f7000410480bf00f602cc07a85ab0096356456280b10102445a059c001226a04ac09f817d12f245d48c3918108fa09a4059407b800201ec88b80c70052012a03dc001018e03d42d5804b00f5031e06f9134817f3adc014804b1dc1028e2d68c5301462792053c001023e462c04ec11f0c7603d42d5804b16c6356456284370162104429440938b5635642f8847b158a10dc05887330d9e0202043c47b0c7e0a141318265014219ec1509254805718fc142824704c61dc401082a307a21c1c01540818b5617c429484370e661c2c32c407b8be211ec21b85b280ef168c043400180ee00040178177223d01de0138001227a01dc03d915d04a6459c8b28089023e027203dc00100ee447c7678013004e44f424591670112421c02e80030bde1cf43d28e4122b21bec8e14077817600a432080011d9e004c013913d22ce0224843807700ba0bac467822305c62f6203bc05d0f1a024c4298531080e102407b832a8003019c0004057805209b4126834b08ae0a0406a8056800304f40138001021601ec76291172102017c0c580772292094c0574077804e445c242805f21021e5c001818f10ca1e9402780ed02424544235887700ee15f425c8593018e3d342ac80be80f7000403d810b03d2038c02f80a7019602043e240cb80be034c1298371015e032a069c05f225245fc242873d023e45aa053c05f00061e943c688490d1a121c1c980d3009e051c05340d3823203f408b91c3004209a41328263040e034c10140e382163a5c75b8065147203c476d810304a60dc402d80e281e321240a38483009e0e4c4db80e39dba2d8c76a407b804e454c03d80e304a6460203dc10b1dc2017c24380e30726462c02791ff230d000601386410052000405d80f100f64524084810680f7009c24380fb2102017c03d40fb890e017c01486410212000c07e87a5026a470a078c0290c82009c7628e9700ca03ec76f91ff1db90006000801301e23b8476f864101763b6c0138ec5023e47fc76a8edd006712fc371817d0e4609a415b8151113e22a423e86990d8600cc51040bb8052190405d413d859e04f404480ef01c7038c89a413d8052346a09dc63b16c502ee14283810176498491e830080f7062c00187a500f604d6134817c81bf190406f404b8c82012a095c0a5214901460958025049a0d2c92380d500a104be0768b148257013c58a4121804e45448ff914c8233032c21788c3020f041c8bf41179c9e47fc72940f1801a004c6ea409381e2024a03ec52100fa150a085c10b0d4a3ada085c01700263f0a084c05f01f5012e055811900960ed2083d1ff22f103ee25f80fb072503f684f91ff214503ee23e893c81eb00140f040f18f7e2cc2071c0c31dc1037e8ff918a802300440b84097812e077c84340dd9b3a1bf428b8621070a1ae2053c08903d228dc032863b224a013c31980df225a029c06e40df801603763918e32813b447c8438ecf013a4562065d13323fe44b2061c05f015d01d600b84850f2e171c4328074813b005c04e40c1898607944c640bd8566098c8ff89410986079431e898c814f10cc05380bd097209ba05ec05f17ad014e02f8052817700a414c40b986ca005202cc0590029011e0238014816b07a400a40b18ba60b22018c0311e5d02763cb805a8063009c86480150062439c02690b08137193431a809b030e189c24983cc813714fc1fe83cc810f138c23d40758b2611a2018c04100ea009c00a90e50c9a00c487381bd0a8a02342b0854f0152164c2d7812d027a02540f290ad200e06b40844075817600548738075009a42a40f086d901b901d685f804121ca47fc03a8087016a190a043d1ff0d1a21fa03ad0e70082439432680df00c20cec26080750152164c8e080170082193419d80a90b2604f42a28ea3038e0edc1ae823280eb1304873804121ca47fc32680df00c2022419d875b004e01d40c885f70b1a15142b0822f09860ccc1f588ad0f3901be66b8a0a807701048644039803202c2011c0cb0151005601180151e5d008e00a90e70046) (ReplayFast.packedGroup 6 0x2c204fc2ab060e4784064409d81120114005801307920f4492f836111a2025a044c0450016004c03d83c9047a014461880a9012e02c41558219062e147c6d086190a26049a028c00b07a201141628013105e044c04b8283004a1c8407385da808b022402240178c76005c94b88110471011600580510162004c167804480a3002c028918a808b02740228f5a813b017c0318e6680cb065400540239002019200ac5450b26008a002c00500290046002801080b7001402d4099800a039204ac00506e1023e00280ae811700140c74073800a061a02cc005055d00e600291ca805700145ba4023800a14ba003c005000d006e002859b0c66189c00d4013817e016401180a70112004a011c02302ba008c05686350caa00ac03980a500723dda039c0590132022c0094039800a016405482c500e5008e02c80390046053c095407583ea0a0418380c8802f08f4325801680db0f440364073800e02c415581f505020c1c10c80c9062e05ec28f84d501d101b618b816280d700140614065800a1214432884910ee2dc44ec405184f60142027c02700e5011e0dd8058807718fc0594039938a008a017c00515e9003e04f8726800b0014000800f004e00ec02791ff00024392007c00500d6003c539802d009e18d48c586470101003e002800d805a3fba002c047012a002c05d80bd001a00e4002805904b6023c724808f000a096c007807522ed003e047800504b601ac02782eb001e02b476b400d801a01b401c8e52801b0164047806b0866016404e81330182088c2bf802f0f421e8c1cd806100ca1efc8f18825112e212c33586690cce25a420784fd0a9200342a382ef05e60b8c38f810f03b222f446481af10da13e437484cc801b003403581330b22040407f85c302ae15d444682e9118e0c2a060c04f18623b7a05ec0bd01de428a05ec06d001502ee005804f254e3fb204ec06b009e001402e800f166e00ba01cc03900b102560058027032a00ec0479150808f002c0ca8046811f001402782c500a2081c3828087858a195418e40518caa0142042c941231501ae076806a80f70b1404a4075809e0014103820505a608f404a4039809e00e40544071805a413a035c04f209e413404692a700150156140805480a30a0418e4039847e30c2017c829001a2d92009c0c50026008e011863f0c82027489a40238046044c417863f0c76187404e802f007201e472a842f00de018484a40398c3a20bc2168f7511ce04aa017c63f013a0472011c0010015006e03e8186802f4a5c3414013a54e462a007c05d0109002e007800b1e6e02fc87f8017221a1314031911322220224835807b2162047c883801321e201d42838eab02fe442a009c01722260224835807b216202fc87f800b1e6e19047da825101763aac885801300e1005e00b91ff2221005e0058f37017e43fc01390f70982018c0279113222208bc00b90f1037a18f4011401780363ed2007c02721ed002e00782b30f36002c14291132222047c060400b801e32143cd837b0566002c88991110986023c4d9400f80163aac05f90ff001e43c4242801700be009c87b910d1706216c42089b7220e444408f807b2161003e007802721ee00bc83580bf21fe002c7558039221a42c401482472216052443284ff00263ed2007d113017a4442005c00b005e41aa005c00b2162014429280470f3609a41598c85017e43fc0a780650f0e38a4007806b2341014600590b1004e43dc05f90ff21e200bc835806500f632143cd82b30516442c24185ef1c52021c57a402f8112444a005c0c720d602fc87f8065004e43dc141879b221a00bc87881311c52014400540c78506322488940bfa22602fc85880c583c2094c04e40bf808e44440df90f70c9a17c488940b98026056205bc23d258a080200ac723002902d61148483085e31cc244884305c62012059c241058a0a141329241053a080203ccf7500f2009c7a640799ee602cc00a81530caa02dc05a8f6f1eae3da425f80b91e86120c40d8de9036a2f147b0829500f102e600a8641254d02de05980150dfe16844a18f72816b009c05a80b30af64a9c7a740b5816603ac7b940b39e6e0004016803081630aac13140ad84a2016202bc05706c102ae12e847708f61a9c05640a9847e044c1128021040a02e419f82ab0431029e16286ff050a18fc1318265032e028c08a823d01ba0802051c63f050a361c35c409d80ce00aa026c0010099026e023803a812b06ec1ac86f2812709e400a408d811a01260168001008200c43cd82b30126012432684c303ca47fc060833b015219c4096854f1ac501260008048812700b4000804100621e6c15990e5011f47fc35084c2811b009c01680012191021e0768786808b018c0224083803200b4091406f80de2e92040c00121ae00b48ba402b83c202dc027802a808f011c03d865503f202d203dc027007243fc87b8047222617ec88980b7222607a42d58d590db211ec23e84b9220e2f048784039a21a011c889807b21ee020423081e90071020625f846103d20ddc044809500ca441c2b790f080f743dc0f4807b08c200e6044809500ca00e47da407b897e11840f48089012a019403d808121de15bc88140818102056c878408180ca43b400e848309fe1cc203dc65b023600fc0e990f080e7343c19480ab00e603e2023c1e9008e))) (q (ReplayFast.packedGroup 5 0x4332004c0030002003c00980090062004402040098006004c026918b0016004c001804d226a00f4004400b8026002c00880088017005c0078003002600743e3804d231604ac7ba91751dc2029408d806106ee00fc037800b0b0a01dc05c842b06c60de200bc013001e000c00e84f1009a00bc72a40138006004c0169166802b0074001805b10021e3c28482e317d9004e001800121a5003e013800f22790046001804d00021e6c64282b30b6a139c16f837b015646a4082400d8982018c4298865110600542374005801a0014001802d230d00160138005001a0024001802d22ce00b489a802d0022454c25f80431ca9004617a8019005a00440098095228e00bc01680690a12008c7644013805a017c0178ec900d23b62008c02d0022017c0178ee0802300b4008809522a9004632d811b011600fa006c00300020332004c00300020334002800900060134008800d009e44d2006c0270032000c0268377001a454a008c04b00050026004800f804e000c02691528017000c0268001020a1dc2004c00b000600040208005001e02940058005000600040208019009a082489a918b09e20164323811b1caa166c2d1868100fa006c0398d3d001203cc0508105003e075c048400f8032000c0269135001b1f1c040400b80060004020800500160064001804d010a04ac02e88b722e9002e0028003009a4604001800100820064026800b04561994429889900723954219840f13d612e438b8edc8017000c0268085010100260d08036800b000c000800d01c1000e003800b008e0b14022801300520084001807b0012027c0138004801300241e380470016000c03d81950482004410b8215001e01948c54011808e00a40058009078e000c03d802700420094022801300aa462c068810d0009002600480030016011c16280c90552098a004c0030016011c16280748007004402380290016000c0ca800907a2021c0108025002645948b98e5322660b9c76f401180160654023802900060b1401d82850146098c132811506fe08f404382010cf602640238285001600ec00182c501b900263258017016d00168b391351caa3dd48a984c10021000e013800b008e001c0fd8633043e0c240fe826506aa0024417800300f60d7c03683191ee6428c0ed904c8007002c0238007004a002441780050c7e190402280130f021df4001885f233221048b391351caa3dd4015845100a1019638a874b231d01460478ec0808f002c0138093013501160328045004e026a022c00b00260b14022808900ce20bc0898051008e025c141802502221dc2033c0670016027402282c50026025c003809f03ea) (q (ReplayFast.packedGroup 3 0x440058009001a018c001802d00021e34041802f006500160098009000a00540058003005a01ac77140058016003c0038003005a00143cd82b3190a0a1c03f891500ad001600983e7000900560078003001600b40048461002a00bc01a40158026003c0048d3d0a62002c06c859300a6000c0168ee08027003c001800b005a00242308013007200d48c540138006002c0169134801f002c0078071000500460058003005a0472007c00f0006002c0168009004e44d48c59153002a01ac0408ee106ee00bc8c080b51ca9003e001800b005a0c44092855500723952005c0030016000402490e68017000c0008027011a) (ReplayFast.packedGroup 0 0x500f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37280 : (runProg 6 (evenMask 217) (s37280,get4 s37280 0) p37280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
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
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h25 h50 h57 h67 h69 h74 h85 h89 h105 h117 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s37280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7306 u61 61),(R u1 Z4 1)⟩,⟨(R Z931 u81 81),Z5015,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1759 u97 97),Z5895,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2436 112),(R (R Z6763 u61 61) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z286,Z3738,(R (R Z7458 u58 58) u122 122),Z286⟩,⟨(R u85 Z1126 85),Z5138,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1929,(R Z6164 u59 59),Z1929,Z1929⟩,⟨Z2675,Z6922,Z2675,Z2675⟩⟩,⟨⟨(R Z483 u9 9),Z4758,(R Z7610 u59 59),(R Z483 u9 9)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5286,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2041 48),Z6332,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3030,Z7058,Z3030,Z3030⟩⟩,⟨⟨(R Z666 u69 69),Z4937,(R (R (R Z7847 u58 58) u61 61) u122 122),(R Z666 u69 69)⟩,⟨(R u96 Z1556 96),Z5596,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),(R Z6594 u59 59),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R Z7182 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R Z7360 u59 59),(R u65 Z64 65)⟩,⟨(R (R Z988 u67 67) u81 81),Z5053,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6010,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R (R Z6803 u58 58) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z308,Z3817,(R Z7484 u59 59),Z308⟩,⟨(R u85 Z1177 85),Z5178,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1959,(R Z6209 u74 74),Z1959,Z1959⟩,⟨Z2773,Z6953,Z2773,Z2773⟩⟩,⟨⟨Z548,Z4814,(R Z7746 u59 59),Z548⟩,⟨(R Z1407 u89 89),Z5339,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2110 105),Z6377,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3077 u59 59),(R Z7080 u59 59),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R Z718 u74 74),Z4953,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1582 32),Z5645,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,Z6656,Z2329,Z2329⟩,⟨Z3355,(R Z7207 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3632,Z7388,(R Z164 u3 3)⟩,⟨Z1019,Z5071,Z1019,Z1019⟩,⟨Z1846,Z6052,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R (R Z6860 u58 58) u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3860,(R Z7529 u59 59),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1215 32),Z5223,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z6236,Z1990,Z1990⟩,⟨Z2797,Z7004,Z2797,Z2797⟩⟩,⟨⟨Z591,Z4867,Z7783,Z591⟩,⟨(R u96 Z1444 96),Z5374,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2167 105),Z6428,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z3182 u61 61),Z7133,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z748,Z4977,Z748,Z748⟩,⟨(R u32 Z1635 32),Z5704,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2360 48),(R Z6700 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R Z7253 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3666,(R Z7409 u59 59),(R u1 Z205 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5110,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1871,Z6107,Z1871,Z1871⟩,⟨Z2647,Z6895,Z2647,Z2647⟩⟩,⟨⟨Z386,Z3883,(R Z7562 u59 59),Z386⟩,⟨(R u25 Z1255 25),Z5257,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2016,(R (R Z6282 u58 58) u122 122),Z2016,Z2016⟩,⟨Z2840,(R (R (R Z7035 u58 58) u61 61) u122 122),Z2840,Z2840⟩⟩,⟨⟨Z634,Z4921,(R (R Z7812 u58 58) u122 122),Z634⟩,⟨(R Z1515 u89 89),Z5505,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u105 Z2231 105),Z6550,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3260,(R (R Z7160 u58 58) u122 122),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4995,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5785,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z6739,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3447,(R (R (R Z7280 u58 58) u74 74) u122 122),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,Z7315,Z35⟩,⟨Z936,Z5028,Z936,Z936⟩,⟨(R Z1763 u97 97),Z5958,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2458 48),Z6774,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z290,Z3760,(R Z7466 u59 59),Z290⟩,⟨(R u85 Z1130 85),Z5142,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1936,(R Z6172 u74 74),Z1936,Z1936⟩,⟨Z2679,(R (R Z6929 u58 58) u122 122),Z2679,Z2679⟩⟩,⟨⟨Z519,Z4772,(R Z7621 u59 59),Z519⟩,⟨Z1360,Z5291,Z1360,Z1360⟩,⟨(R u48 Z2048 48),(R (R Z6339 u58 58) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,Z7064,Z3035,Z3035⟩⟩,⟨⟨Z671,Z4941,(R (R Z7851 u59 59) u61 61),Z671⟩,⟨(R u96 Z1560 96),Z5618,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6606,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,(R (R Z7186 u59 59) u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7366,(R u65 Z71 65)⟩,⟨Z992,Z5059,Z992,Z992⟩,⟨Z1819,(R (R Z6020 u58 58) u122 122),Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R (R Z6815 u58 58) u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z315,Z3824,Z7491,Z315⟩,⟨(R u85 Z1185 85),Z5186,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1969,(R Z6214 u74 74),Z1969,Z1969⟩,⟨Z2777,Z6961,Z2777,Z2777⟩⟩,⟨⟨(R Z560 u67 67),Z4828,(R (R Z7760 u58 58) u122 122),(R Z560 u67 67)⟩,⟨Z1411,Z5345,Z1411,Z1411⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6386,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3101 u122 122),Z7086,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z723 u74 74),Z4960,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5666,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2335,(R Z6666 u59 59),Z2335,Z2335⟩,⟨Z3384,(R (R (R Z7212 u58 58) u74 74) u122 122),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z180,Z3641,(R Z7393 u59 59),Z180⟩,⟨Z1024,Z5077,Z1024,Z1024⟩,⟨Z1851,Z6078,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z6872 u59 59),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3864,(R (R Z7536 u58 58) u122 122),Z354⟩,⟨(R u32 Z1221 32),Z5230,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1997,Z6240,Z1997,Z1997⟩,⟨Z2821,(R Z7008 u61 61),Z2821,Z2821⟩⟩,⟨⟨(R Z614 u74 74),Z4900,(R (R Z7788 u58 58) u122 122),(R Z614 u74 74)⟩,⟨(R u96 Z1451 96),Z5393,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2207,Z6436,Z2207,Z2207⟩,⟨(R Z3206 u122 122),Z7137,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z767,Z4982,Z767,Z767⟩,⟨(R u96 Z1644 96),Z5720,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z6708 u58 58) u61 61) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,(R Z7257 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z257,Z3675,Z7417,Z257⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨(R Z1893 u33 33),Z6120,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6901 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z4733,(R (R Z7566 u59 59) u61 61),Z405⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5261,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2020,(R Z6288 u59 59),Z2020,Z2020⟩,⟨Z2847,(R Z7039 u74 74),Z2847,Z2847⟩⟩,⟨⟨(R Z643 u9 9),Z4925,(R (R Z7817 u59 59) u61 61),(R Z643 u9 9)⟩,⟨(R u32 Z1522 32),Z5525,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R (R Z6558 u58 58) u122 122),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7164 u58 58) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z4999,Z883,Z883⟩,⟨Z1723,Z5816,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z6745 u58 58) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R (R (R Z7287 u58 58) u74 74) u122 122),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3512,Z7322,(R u1 Z39 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5032,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5970,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2468 48),Z6784,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3764,(R (R Z7476 u58 58) u122 122),(R Z295 u69 69)⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨Z1950,(R Z6180 u74 74),Z1950,Z1950⟩,⟨Z2749,Z6937,Z2749,Z2749⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4778,(R (R (R Z7630 u58 58) u59 59) u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u25 Z1374 25),Z5304,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2064 112),(R Z6346 u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3045,Z7068,Z3045,Z3045⟩⟩,⟨⟨Z679,Z4945,Z679,Z679⟩,⟨(R u32 Z1574 32),Z5624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R (R Z6620 u58 58) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,(R Z7193 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z153,Z3613,Z7372,Z153⟩,⟨Z1002,Z5063,Z1002,Z1002⟩,⟨Z1824,(R Z6036 u74 74),Z1824,Z1824⟩,⟨(R u112 Z2487 112),Z6844,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3828,(R (R Z7498 u58 58) u122 122),(R Z322 u3 3)⟩,⟨(R u85 Z1189 85),Z5197,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1973,(R Z6220 u74 74),Z1973,Z1973⟩,⟨(R Z2781 u117 117),Z6993,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z565,Z4843,(R Z7765 u61 61),Z565⟩,⟨(R u32 Z1418 32),Z5354,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,(R (R Z6392 u58 58) u122 122),Z2136,Z2136⟩,⟨Z3147,(R Z7093 u59 59),Z3147,Z3147⟩⟩,⟨⟨Z737,Z4969,Z737,Z737⟩,⟨(R u96 Z1606 96),Z5676,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R (R Z6678 u58 58) u122 122),Z2341,Z2341⟩,⟨Z3393,(R Z7219 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3649,(R (R Z7397 u59 59) u61 61),(R Z188 u67 67)⟩,⟨Z1036,Z5089,Z1036,Z1036⟩,⟨Z1856,(R (R Z6090 u58 58) u122 122),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z6879 u59 59),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3874,Z7542,Z365⟩,⟨(R u96 Z1236 96),Z5238,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z6262,Z2004,Z2004⟩,⟨Z2831,(R Z7014 u59 59),Z2831,Z2831⟩⟩,⟨⟨Z620,Z4907,(R (R (R Z7794 u58 58) u59 59) u122 122),Z620⟩,⟨(R u96 Z1458 96),Z5414,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2219 105),(R (R Z6440 u58 58) u122 122),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3211,Z7146,Z3211,Z3211⟩⟩,⟨⟨Z773,Z4986,Z773,Z773⟩,⟨(R u96 Z1648 96),Z5743,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R Z6714 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,(R (R (R Z7262 u58 58) u74 74) u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z263,Z3708,Z7447,Z263⟩,⟨Z1113,Z5125,Z1113,Z1113⟩,⟨Z1899,Z6139,Z1899,Z1899⟩,⟨Z2665,(R Z6907 u74 74),Z2665,Z2665⟩⟩,⟨⟨Z470,Z4739,(R (R Z7594 u58 58) u122 122),Z470⟩,⟨(R u25 Z1312 25),Z5265,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2025,Z6296,Z2025,Z2025⟩,⟨Z2866,(R Z7045 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z650,Z4929,(R Z7838 u59 59),Z650⟩,⟨(R u32 Z1532 32),Z5548,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z6566 u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7168 u59 59),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5004,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5859,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6751 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,(R (R (R Z7292 u59 59) u61 61) u74 74),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3531,(R (R Z7329 u58 58) u122 122),(R u1 Z43 1)⟩,⟨(R (R Z983 u67 67) u81 81),Z5036,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨(R u112 Z2474 112),Z6796,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z300,Z3800,(R (R Z7480 u58 58) u122 122),Z300⟩,⟨Z1166,Z5161,Z1166,Z1166⟩,⟨Z1955,(R Z6194 u74 74),Z1955,Z1955⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6944 u59 59),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z541,Z4787,(R Z7739 u59 59),Z541⟩,⟨Z1395,Z5330,Z1395,Z1395⟩,⟨(R u112 Z2071 112),Z6362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3049 u121 121),Z7076,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z694,Z4949,Z694,Z694⟩,⟨(R u32 Z1578 32),Z5633,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6624 u59 59),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3339,(R (R Z7200 u59 59) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3617,Z7384,Z159⟩,⟨Z1015,Z5067,Z1015,Z1015⟩,⟨Z1834,Z6044,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6851,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z336,Z3832,Z7523,Z336⟩,⟨Z1193,Z5203,Z1193,Z1193⟩,⟨Z1977,(R (R (R Z6224 u58 58) u74 74) u122 122),Z1977,Z1977⟩,⟨(R Z2785 u117 117),(R Z6999 u59 59),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z574,Z4861,Z7770,Z574⟩,⟨(R u32 Z1430 32),Z5360,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6416,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7105 u59 59),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z741,Z4973,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5686,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R (R Z6692 u58 58) u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7248 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3658,Z7403,(R Z192 u67 67)⟩,⟨Z1040,Z5100,Z1040,Z1040⟩,⟨Z1865,(R Z6100 u61 61),Z1865,Z1865⟩,⟨Z2626,(R Z6884 u74 74),Z2626,Z2626⟩⟩,⟨⟨Z379,Z3878,(R Z7555 u59 59),Z379⟩,⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,Z6274,Z2010,Z2010⟩,⟨(R Z2835 u117 117),(R Z7026 u61 61),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z627,Z4911,(R (R Z7805 u58 58) u122 122),Z627⟩,⟨(R u85 Z1501 85),Z5441,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u105 Z2227 105),(R Z6448 u61 61),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3236 u59 59),(R Z7150 u59 59),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4991,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5749,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R Z6731 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,(R Z7268 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z270,Z3715,(R Z7452 u61 61),Z270⟩,⟨Z1121,Z5132,Z1121,Z1121⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6156,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2671,(R Z6912 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z475,Z4745,(R Z7603 u59 59),Z475⟩,⟨Z1324,Z5271,Z1324,Z1324⟩,⟨Z2029,Z6314,Z2029,Z2029⟩,⟨Z2888,(R (R (R Z7050 u58 58) u74 74) u122 122),Z2888,Z2888⟩⟩,⟨⟨Z657,Z4933,(R (R Z7843 u58 58) u122 122),Z657⟩,⟨(R u96 Z1546 96),Z5585,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6586,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3317,(R Z7174 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z924,Z5010,Z924,Z924⟩,⟨Z1753,Z5875,Z1753,Z1753⟩,⟨(R u112 Z2432 112),(R Z6758 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3489,Z7298,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3498,Z7310,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z932 u81 81),Z5018,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1760 u97 97),(R (R Z5943 u58 58) u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2437 112),Z6769,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z287,Z3756,(R Z7459 u59 59),Z287⟩,⟨(R u85 Z1127 85),Z5139,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1930,(R Z6166 u61 61),Z1930,Z1930⟩,⟨Z2676,Z6924,Z2676,Z2676⟩⟩,⟨⟨(R Z484 u9 9),Z4763,Z7618,(R Z484 u9 9)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5287,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2044 48),Z6334,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,Z7059,Z3031,Z3031⟩⟩,⟨⟨(R Z668 u69 69),Z4938,(R (R Z7848 u59 59) u61 61),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),Z5597,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z6596 u59 59),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,(R Z7183 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R Z7361 u61 61),(R u65 Z65 65)⟩,⟨Z989,Z5055,Z989,Z989⟩,⟨(R (R Z1815 u67 67) u97 97),Z6012,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R Z6804 u59 59),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z309,Z3820,(R (R (R Z7486 u58 58) u59 59) u122 122),Z309⟩,⟨(R u85 Z1178 85),Z5183,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1960,(R Z6210 u74 74),Z1960,Z1960⟩,⟨Z2774,(R (R Z6956 u58 58) u122 122),Z2774,Z2774⟩⟩,⟨⟨Z550,Z4816,Z7755,Z550⟩,⟨(R Z1408 u89 89),Z5340,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2113 105),Z6378,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R Z3078 u58 58),(R Z7081 u61 61),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z719 u74 74),Z4956,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1599 96),Z5648,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2332 105),Z6658,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3357,(R Z7209 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3633,(R (R Z7389 u58 58) u122 122),(R Z165 u3 3)⟩,⟨Z1021,Z5072,Z1021,Z1021⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R Z2574 u122 122),(R Z6861 u59 59),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R Z351 u67 67),Z3861,(R Z7530 u61 61),(R Z351 u67 67)⟩,⟨(R u32 Z1216 32),Z5224,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1992,Z6237,Z1992,Z1992⟩,⟨(R (R Z2808 u51 51) u53 53),Z7005,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z600,Z4875,(R (R Z7784 u58 58) u122 122),Z600⟩,⟨(R u96 Z1445 96),Z5376,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6430,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z3184 u58 58),(R (R Z7134 u58 58) u122 122),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z749,Z4978,Z749,Z749⟩,⟨(R u32 Z1636 32),Z5706,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6702 u58 58) u59 59) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,(R (R (R Z7254 u58 58) u74 74) u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3668,(R Z7410 u61 61),(R u1 Z207 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5115,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨Z2648,(R (R Z6898 u58 58) u122 122),Z2648,Z2648⟩⟩,⟨⟨Z392,Z3884,(R Z7563 u61 61),Z392⟩,⟨(R u57 (R u25 Z1258 25) 57),Z5258,(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,⟨Z2017,(R (R Z6283 u58 58) u122 122),Z2017,Z2017⟩,⟨Z2841,(R (R Z7036 u59 59) u61 61),Z2841,Z2841⟩⟩,⟨⟨Z638,Z4922,(R Z7813 u59 59),Z638⟩,⟨Z1519,Z5508,Z1519,Z1519⟩,⟨Z2232,Z6552,Z2232,Z2232⟩,⟨Z3261,(R Z7161 u59 59),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4996,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5810,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z6740,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,(R (R Z7281 u59 59) u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R (R Z7317 u58 58) u122 122),(R u1 Z36 1)⟩,⟨Z941,Z5029,Z941,Z941⟩,⟨Z1765,(R Z5962 u74 74),Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R (R Z6776 u58 58) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z292,Z3761,(R Z7467 u61 61),Z292⟩,⟨(R u85 Z1131 85),Z5143,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1943,(R Z6174 u74 74),Z1943,Z1943⟩,⟨Z2680,(R Z6930 u59 59),Z2680,Z2680⟩⟩,⟨⟨Z522,Z4773,(R (R Z7624 u58 58) u122 122),Z522⟩,⟨(R u25 Z1363 25),Z5293,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R u48 Z2050 48),(R (R Z6340 u58 58) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3042,(R (R Z7065 u58 58) u122 122),Z3042,Z3042⟩⟩,⟨⟨Z676,Z4942,(R (R (R (R Z7852 u58 58) u59 59) u61 61) u122 122),Z676⟩,⟨(R u96 Z1561 96),Z5620,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6614,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R Z7188 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3566,(R (R Z7367 u58 58) u122 122),(R Z87 u74 74)⟩,⟨Z993,Z5060,Z993,Z993⟩,⟨Z1820,(R Z6026 u61 61),Z1820,Z1820⟩,⟨(R u112 Z2483 112),(R Z6816 u59 59),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z316,Z3825,Z7492,Z316⟩,⟨(R u85 Z1186 85),Z5189,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1970,(R Z6215 u74 74),Z1970,Z1970⟩,⟨Z2778,(R (R Z6968 u58 58) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R Z562 u67 67),Z4829,(R Z7761 u59 59),(R Z562 u67 67)⟩,⟨(R Z1412 u89 89),Z5348,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R Z6389 u58 58) u122 122),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3103,Z7087,Z3103,Z3103⟩⟩,⟨⟨Z724,Z4966,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5668,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2338 105),(R Z6668 u59 59),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3385,(R (R Z7213 u59 59) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z183,Z3642,(R Z7394 u61 61),Z183⟩,⟨Z1025,Z5078,Z1025,Z1025⟩,⟨Z1852,Z6082,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z6875 u58 58) u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3866,(R Z7537 u59 59),Z356⟩,⟨(R u96 Z1229 96),Z5231,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1999,Z6242,Z1999,Z1999⟩,⟨Z2822,Z7010,Z2822,Z2822⟩⟩,⟨⟨Z616,Z4904,(R Z7789 u59 59),Z616⟩,⟨(R u96 Z1452 96),Z5394,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6437 u58 58) u122 122),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R Z3207 u122 122),Z7139,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z768,Z4983,Z768,Z768⟩,⟨(R u96 Z1645 96),Z5724,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R (R Z6710 u59 59) u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3428,(R Z7259 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z258,Z3677,(R (R Z7420 u58 58) u122 122),Z258⟩,⟨Z1107,Z5119,Z1107,Z1107⟩,⟨(R (R Z1894 u33 33) u53 53),Z6130,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6902 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z443 65),Z4734,Z7589,(R u65 Z443 65)⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨Z2021,(R Z6290 u61 61),Z2021,Z2021⟩,⟨Z2862,(R Z7040 u74 74),Z2862,Z2862⟩⟩,⟨⟨(R Z644 u9 9),Z4926,(R (R Z7834 u58 58) u122 122),(R Z644 u9 9)⟩,⟨(R u32 Z1523 32),Z5537,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R (R Z6559 u58 58) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7165 u59 59),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z894,Z5000,Z894,Z894⟩,⟨Z1725,Z5828,Z1725,Z1725⟩,⟨(R u48 Z2409 48),(R Z6746 u59 59),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R (R Z7288 u59 59) u74 74),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3515,Z7324,(R u1 Z40 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5033,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5974,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6787,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3793,(R Z7477 u59 59),(R Z296 u69 69)⟩,⟨Z1147,Z5147,Z1147,Z1147⟩,⟨Z1951,(R Z6182 u74 74),Z1951,Z1951⟩,⟨Z2750,Z6940,Z2750,Z2750⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4779,(R (R (R Z7631 u58 58) u61 61) u122 122),(R (R Z536 u3 3) u9 9)⟩,⟨Z1377,Z5305,Z1377,Z1377⟩,⟨(R u112 Z2065 112),(R Z6348 u61 61),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3046 u121 121),Z7072,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z680,Z4946,Z680,Z680⟩,⟨(R u32 Z1575 32),Z5625,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R Z6621 u59 59),Z2295,Z2295⟩,⟨Z3333,(R Z7194 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z154,Z3614,Z7373,Z154⟩,⟨Z1004,Z5064,Z1004,Z1004⟩,⟨Z1828,Z6038,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R (R Z6845 u58 58) u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3829,(R Z7499 u59 59),(R Z323 u3 3)⟩,⟨(R u85 Z1190 85),Z5198,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1974,(R (R (R Z6221 u58 58) u74 74) u122 122),Z1974,Z1974⟩,⟨(R Z2782 u117 117),Z6996,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z567,Z4848,(R (R (R Z7766 u58 58) u59 59) u122 122),Z567⟩,⟨(R u32 Z1419 32),Z5355,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2151,(R Z6394 u59 59),Z2151,Z2151⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7094 u61 61),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z738,Z4970,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5679,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,(R (R Z6680 u58 58) u122 122),Z2345,Z2345⟩,⟨Z3394,(R Z7221 u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3651,Z7398,(R Z189 u67 67)⟩,⟨Z1037,Z5091,Z1037,Z1037⟩,⟨Z1858,(R (R Z6092 u58 58) u122 122),Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R (R (R Z6881 u58 58) u59 59) u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z374,Z3875,(R (R Z7543 u58 58) u122 122),Z374⟩,⟨(R u96 Z1238 96),Z5241,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,Z6269,Z2006,Z2006⟩,⟨Z2832,(R Z7015 u61 61),Z2832,Z2832⟩⟩,⟨⟨Z621,Z4908,(R (R (R Z7795 u58 58) u61 61) u122 122),Z621⟩,⟨Z1463,Z5434,Z1463,Z1463⟩,⟨Z2223,(R Z6442 u59 59),Z2223,Z2223⟩,⟨(R (R Z3232 u59 59) u61 61),Z7147,(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z774,Z4987,Z774,Z774⟩,⟨(R u96 Z1649 96),Z5744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z6721,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R (R Z7263 u59 59) u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z267,Z3710,Z7449,Z267⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨(R (R Z1918 u97 97) u117 117),Z6140,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2668,(R Z6908 u74 74),Z2668,Z2668⟩⟩,⟨⟨Z471,Z4741,(R Z7595 u59 59),Z471⟩,⟨(R u25 Z1313 25),Z5266,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2026,Z6298,Z2026,Z2026⟩,⟨Z2867,(R Z7047 u74 74),Z2867,Z2867⟩⟩,⟨⟨Z651,Z4930,(R (R (R Z7840 u58 58) u59 59) u122 122),Z651⟩,⟨(R u32 Z1533 32),Z5562,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6570,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7170 u58 58) u59 59) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z5006,Z920,Z920⟩,⟨Z1749,Z5865,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R Z6754 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,Z7293,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3533,Z7354,(R u1 Z44 1)⟩,⟨(R Z984 u81 81),Z5042,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1808,Z5998,Z1808,Z1808⟩,⟨(R u112 Z2475 112),Z6797,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z302,Z3810,(R Z7481 u59 59),Z302⟩,⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z1956,(R Z6196 u74 74),Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6945 u61 61),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z542,Z4789,Z7742,Z542⟩,⟨Z1396,Z5332,Z1396,Z1396⟩,⟨(R u112 Z2073 112),Z6364,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3051 u121 121),Z7077,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z695,Z4950,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5634,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2326 105),(R Z6626 u61 61),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3341,(R Z7202 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,Z3618,(R (R Z7385 u58 58) u122 122),Z160⟩,⟨Z1016,Z5068,Z1016,Z1016⟩,⟨Z1843,Z6046,Z1843,Z1843⟩,⟨(R u113 Z2552 113),(R (R Z6853 u58 58) u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z346,Z3854,Z7525,Z346⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z1987,(R (R Z6226 u59 59) u74 74),Z1987,Z1987⟩,⟨Z2787,(R Z7000 u61 61),Z2787,Z2787⟩⟩,⟨⟨Z586,Z4862,Z7772,Z586⟩,⟨(R u32 Z1431 32),Z5362,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2161 u41 41) u58 58),Z6418,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7106 u61 61),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z742,Z4974,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5689,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R Z6695 u59 59),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R Z7249 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3661,Z7405,(R u1 Z195 1)⟩,⟨Z1041,Z5102,Z1041,Z1041⟩,⟨Z1866,(R Z6102 u74 74),Z1866,Z1866⟩,⟨Z2628,Z6886,Z2628,Z2628⟩⟩,⟨⟨Z380,Z3879,(R (R Z7558 u58 58) u122 122),Z380⟩,⟨(R u96 Z1245 96),Z5248,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,Z6278,Z2013,Z2013⟩,⟨(R Z2836 u117 117),(R (R Z7028 u58 58) u122 122),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z628,Z4913,(R Z7806 u59 59),Z628⟩,⟨Z1502,Z5453,Z1502,Z1502⟩,⟨(R u105 Z2228 105),Z6534,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3248,(R Z7151 u61 61),Z3248,Z3248⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4992,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5760,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z6732,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3443,(R (R (R Z7269 u58 58) u74 74) u122 122),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z272,Z3719,Z7455,Z272⟩,⟨(R u85 Z1122 85),Z5133,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6158 u58 58) u122 122),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2672,(R (R (R Z6914 u58 58) u74 74) u122 122),Z2672,Z2672⟩⟩,⟨⟨Z476,Z4751,Z7607,Z476⟩,⟨(R Z1333 u58 58),Z5272,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2032 48),Z6318,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2890,(R (R Z7051 u59 59) u74 74),Z2890,Z2890⟩⟩,⟨⟨Z660,Z4934,(R Z7844 u59 59),Z660⟩,⟨(R u96 Z1547 96),Z5589,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6588,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3318,(R Z7178 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z925,Z5011,Z925,Z925⟩,⟨Z1754,Z5879,Z1754,Z1754⟩,⟨(R u112 Z2433 112),(R Z6760 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7311,(R u65 Z21 65)⟩,⟨(R Z933 u81 81),Z5019,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1761 u97 97),Z5954,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2456 48),Z6770,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z288,Z3758,Z7464,Z288⟩,⟨(R u85 Z1128 85),Z5140,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1931,(R Z6168 u61 61),Z1931,Z1931⟩,⟨Z2677,Z6926,Z2677,Z2677⟩⟩,⟨⟨Z512,Z4768,Z7619,Z512⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5288,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2045 48),Z6336,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,Z7060,Z3032,Z3032⟩⟩,⟨⟨(R Z669 u69 69),Z4939,(R (R (R Z7849 u58 58) u59 59) u122 122),(R Z669 u69 69)⟩,⟨(R u96 Z1558 96),Z5603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6598 u61 61),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7184 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,Z7362,(R u65 Z67 65)⟩,⟨Z990,Z5057,Z990,Z990⟩,⟨(R (R Z1817 u67 67) u97 97),Z6014,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),Z6808,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z310,Z3821,(R (R (R Z7487 u58 58) u61 61) u122 122),Z310⟩,⟨Z1180,Z5184,Z1180,Z1180⟩,⟨Z1967,(R Z6211 u74 74),Z1967,Z1967⟩,⟨Z2775,(R Z6957 u59 59),Z2775,Z2775⟩⟩,⟨⟨Z551,Z4818,(R (R Z7756 u58 58) u122 122),Z551⟩,⟨(R Z1409 u89 89),Z5342,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2116 105),Z6382,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3086,Z7082,Z3086,Z3086⟩⟩,⟨⟨(R Z720 u74 74),Z4958,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5649,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2333 105),(R (R Z6662 u58 58) u122 122),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3372,(R Z7210 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z178,Z3635,(R Z7390 u59 59),Z178⟩,⟨Z1022,Z5075,Z1022,Z1022⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3862,Z7531,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z5225,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1993,Z6238,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7006 u58 58) u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z612 u74 74),Z4879,(R Z7785 u59 59),(R Z612 u74 74)⟩,⟨(R u96 Z1446 96),Z5380,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,⟨Z3192,(R Z7135 u59 59),Z3192,Z3192⟩⟩,⟨⟨Z761,Z4979,Z761,Z761⟩,⟨(R u32 Z1642 32),Z5707,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6704 u58 58) u59 59) u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R (R Z7255 u59 59) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3670,Z7413,(R u1 Z212 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5116,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1875,Z6114,Z1875,Z1875⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6899 u59 59),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3885,(R (R (R Z7564 u58 58) u59 59) u122 122),Z403⟩,⟨(R u57 (R u25 Z1261 25) 57),Z5259,(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,⟨Z2018,(R (R Z6284 u58 58) u122 122),Z2018,Z2018⟩,⟨Z2843,(R Z7037 u74 74),Z2843,Z2843⟩⟩,⟨⟨(R Z639 u9 9),Z4923,(R (R (R Z7815 u58 58) u59 59) u122 122),(R Z639 u9 9)⟩,⟨(R u32 Z1520 32),Z5511,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2235,Z6554,Z2235,Z2235⟩,⟨Z3262,(R Z7162 u61 61),Z3262,Z3262⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4997,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),Z5813,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6742,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,(R (R (R Z7284 u58 58) u74 74) u122 122),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7318 u59 59),(R u1 Z37 1)⟩,⟨(R (R Z957 u3 3) u17 17),Z5030,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5964 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6777 u59 59),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z293,Z3762,Z7474,Z293⟩,⟨Z1133,Z5144,Z1133,Z1133⟩,⟨Z1946,(R Z6176 u74 74),Z1946,Z1946⟩,⟨Z2734,Z6932,Z2734,Z2734⟩⟩,⟨⟨Z531,Z4774,(R (R Z7627 u58 58) u122 122),Z531⟩,⟨(R u25 Z1371 25),Z5298,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2058 112),(R Z6342 u59 59),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3043,(R Z7066 u59 59),Z3043,Z3043⟩⟩,⟨⟨Z677,Z4943,Z677,Z677⟩,⟨Z1572,Z5621,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z6616,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3327,(R Z7189 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7368 u59 59),Z141⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R u112 Z2484 112),Z6839,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z320,Z3826,Z7493,Z320⟩,⟨(R u85 Z1187 85),Z5195,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1971,(R Z6216 u74 74),Z1971,Z1971⟩,⟨Z2779,(R Z6969 u59 59),Z2779,Z2779⟩⟩,⟨⟨(R Z563 u67 67),Z4834,(R (R Z7763 u58 58) u122 122),(R Z563 u67 67)⟩,⟨Z1413,Z5350,Z1413,Z1413⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R Z6390 u58 58) u122 122),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R Z3104 u122 122),Z7089,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z735,Z4967,Z735,Z735⟩,⟨(R u96 Z1604 96),Z5669,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2339 105),(R Z6670 u61 61),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3388,(R (R Z7214 u61 61) u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z186,Z3644,(R (R (R Z7395 u58 58) u59 59) u122 122),Z186⟩,⟨Z1031,Z5083,Z1031,Z1031⟩,⟨Z1853,Z6084,Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z6876 u59 59),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3868,(R Z7538 u61 61),Z359⟩,⟨(R u96 Z1232 96),Z5235,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2001,Z6254,Z2001,Z2001⟩,⟨Z2823,Z7012,Z2823,Z2823⟩⟩,⟨⟨(R Z617 u74 74),Z4905,(R (R Z7791 u58 58) u122 122),(R Z617 u74 74)⟩,⟨(R u96 Z1456 96),Z5412,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2217 105),(R (R Z6438 u58 58) u122 122),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3208,(R (R Z7142 u58 58) u122 122),Z3208,Z3208⟩⟩,⟨⟨Z771,Z4984,Z771,Z771⟩,⟨(R u96 Z1646 96),Z5727,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R (R Z6712 u59 59) u61 61),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,(R Z7260 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z261,Z3680,(R Z7421 u59 59),Z261⟩,⟨Z1108,Z5122,Z1108,Z1108⟩,⟨(R (R Z1896 u33 33) u53 53),Z6134,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2661,(R Z6903 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4735,Z7591,(R u105 (R u65 Z447 65) 105)⟩,⟨(R u25 Z1309 25),Z5263,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2022,(R Z6292 u61 61),Z2022,Z2022⟩,⟨Z2864,(R Z7043 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z645,Z4927,(R Z7835 u59 59),Z645⟩,⟨(R u32 Z1530 32),Z5543,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R (R Z6560 u58 58) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7166 u61 61),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5001,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5832,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6748 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3458,(R (R (R (R Z7290 u58 58) u59 59) u74 74) u122 122),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3528,Z7326,(R u1 Z41 1)⟩,⟨Z967,Z5034,Z967,Z967⟩,⟨Z1796,Z5978,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R (R Z6790 u58 58) u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3794,(R Z7478 u61 61),(R Z297 u69 69)⟩,⟨Z1148,Z5152,Z1148,Z1148⟩,⟨Z1953,(R Z6183 u74 74),Z1953,Z1953⟩,⟨Z2754,Z6942,Z2754,Z2754⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4780,(R (R Z7632 u59 59) u61 61),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1385 u59 59),Z5306,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2067 112),Z6350,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u121 121),Z7073,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z692,Z4947,Z692,Z692⟩,⟨(R u32 Z1576 32),Z5628,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2304,(R Z6622 u59 59),Z2304,Z2304⟩,⟨Z3335,(R Z7197 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z156,Z3615,(R (R Z7374 u58 58) u122 122),Z156⟩,⟨Z1005,Z5065,Z1005,Z1005⟩,⟨Z1830,Z6040,Z1830,Z1830⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z6846 u59 59),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩⟩,⟨⟨(R Z326 u3 3),Z3830,(R Z7500 u61 61),(R Z326 u3 3)⟩,⟨Z1191,Z5200,Z1191,Z1191⟩,⟨Z1975,(R (R (R Z6222 u58 58) u74 74) u122 122),Z1975,Z1975⟩,⟨(R Z2783 u117 117),Z6997,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z568,Z4854,(R (R (R Z7767 u58 58) u61 61) u122 122),Z568⟩,⟨(R u32 Z1420 32),Z5357,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2154,Z6410,Z2154,Z2154⟩,⟨(R (R Z3153 u117 117) u121 121),Z7099,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z739,Z4971,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5680,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R Z6686 u61 61),Z2348,Z2348⟩,⟨Z3395,(R (R (R Z7224 u58 58) u74 74) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3654,Z7401,(R Z190 u67 67)⟩,⟨Z1038,Z5095,Z1038,Z1038⟩,⟨Z1859,(R Z6094 u59 59),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R (R Z6882 u58 58) u61 61) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z377,Z3876,(R Z7544 u59 59),Z377⟩,⟨(R u96 Z1241 96),Z5242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z6270,Z2007,Z2007⟩,⟨Z2833,(R (R Z7024 u58 58) u122 122),Z2833,Z2833⟩⟩,⟨⟨Z622,Z4909,(R (R Z7796 u59 59) u61 61),Z622⟩,⟨Z1466,Z5436,Z1466,Z1466⟩,⟨Z2224,(R Z6444 u59 59),Z2224,Z2224⟩,⟨(R (R Z3233 u59 59) u61 61),Z7148,(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z775,Z4988,Z775,Z775⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R (R Z6728 u58 58) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,(R Z7266 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z268,Z3712,(R (R Z7450 u58 58) u122 122),Z268⟩,⟨(R Z1116 u21 21),Z5128,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6146,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2669,(R Z6909 u74 74),Z2669,Z2669⟩⟩,⟨⟨Z472,Z4742,(R Z7596 u61 61),Z472⟩,⟨(R u25 Z1315 25),Z5267,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2027,Z6300,Z2027,Z2027⟩,⟨Z2869,(R Z7048 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z654,Z4931,(R (R (R Z7841 u58 58) u61 61) u122 122),Z654⟩,⟨(R u32 Z1534 32),Z5563,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6572,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7171 u58 58) u61 61) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z921,Z5007,Z921,Z921⟩,⟨Z1750,Z5870,Z1750,Z1750⟩,⟨(R u112 Z2430 112),(R Z6755 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3465,Z7294,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3534,Z7356,(R u1 Z45 1)⟩,⟨(R (R Z985 u67 67) u81 81),Z5044,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1812 u97 97),Z6006,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2476 112),Z6800,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z303,Z3813,(R Z7482 u61 61),Z303⟩,⟨Z1173,Z5167,Z1173,Z1173⟩,⟨Z1957,(R Z6198 u74 74),Z1957,Z1957⟩,⟨(R (R Z2759 u50 50) u53 53),Z6946,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z4790,Z7744,Z544⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨(R u112 Z2074 112),Z6366,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,Z7078,Z3052,Z3052⟩⟩,⟨⟨Z697,Z4951,Z697,Z697⟩,⟨(R u32 Z1580 32),Z5636,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2327 105),(R Z6628 u61 61),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3351,(R Z7205 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z161,Z3619,(R Z7386 u59 59),Z161⟩,⟨Z1017,Z5069,Z1017,Z1017⟩,⟨Z1844,Z6048,Z1844,Z1844⟩,⟨(R u113 Z2554 113),(R Z6854 u59 59),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3858,Z7527,(R (R Z347 u67 67) u69 69)⟩,⟨Z1199,Z5213,Z1199,Z1199⟩,⟨Z1988,(R (R Z6228 u59 59) u74 74),Z1988,Z1988⟩,⟨Z2795,Z7001,Z2795,Z2795⟩⟩,⟨⟨Z588,Z4863,(R (R Z7773 u58 58) u122 122),Z588⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2162 u58 58),Z6420,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3158,Z7128,Z3158,Z3158⟩⟩,⟨⟨Z743,Z4975,Z743,Z743⟩,⟨(R u32 Z1632 32),Z5692,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R Z6696 u59 59),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3413,(R Z7251 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3663,Z7407,(R u1 Z199 1)⟩,⟨(R u85 Z1070 85),Z5104,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1869,Z6105,Z1869,Z1869⟩,⟨Z2645,Z6887,Z2645,Z2645⟩⟩,⟨⟨Z382,Z3880,(R Z7559 u59 59),Z382⟩,⟨(R u96 Z1247 96),Z5250,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z6280,Z2014,Z2014⟩,⟨(R Z2837 u117 117),(R (R Z7031 u58 58) u122 122),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z632,Z4915,(R (R Z7809 u58 58) u122 122),Z632⟩,⟨(R u85 Z1507 85),Z5459,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u105 Z2229 105),Z6538,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3250,Z7158,Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4993,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),Z5764,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z6734,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3445,(R (R Z7270 u59 59) u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z284,Z3733,Z7456,Z284⟩,⟨(R u85 Z1124 85),Z5134,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1924,(R (R Z6160 u58 58) u122 122),Z1924,Z1924⟩,⟨Z2673,(R (R Z6915 u59 59) u74 74),Z2673,Z2673⟩⟩,⟨⟨Z478,Z4752,Z7608,Z478⟩,⟨(R (R Z1354 u74 74) u89 89),Z5280,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2038 48),Z6326,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2891,(R (R Z7052 u61 61) u74 74),Z2891,Z2891⟩⟩,⟨⟨Z663,Z4935,(R Z7845 u61 61),Z663⟩,⟨(R u96 Z1548 96),Z5592,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),(R (R Z6590 u58 58) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,(R Z7179 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z928,Z5013,Z928,Z928⟩,⟨Z1755,Z5883,Z1755,Z1755⟩,⟨(R u112 Z2434 112),(R (R (R Z6761 u58 58) u74 74) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3493,(R (R Z7304 u58 58) u122 122),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3501,Z7312,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R Z934 u81 81),Z5021,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1762 u97 97),Z5956,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2457 48),Z6771,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z289,Z3759,(R (R Z7465 u58 58) u122 122),Z289⟩,⟨(R u85 Z1129 85),Z5141,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1934,(R Z6170 u74 74),Z1934,Z1934⟩,⟨Z2678,Z6927,Z2678,Z2678⟩⟩,⟨⟨Z518,Z4769,(R (R Z7620 u58 58) u122 122),Z518⟩,⟨(R (R Z1359 u74 74) u122 122),Z5289,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u48 Z2047 48),(R (R Z6338 u58 58) u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3034,Z7062,Z3034,Z3034⟩⟩,⟨⟨(R Z670 u69 69),Z4940,(R (R (R Z7850 u58 58) u61 61) u122 122),(R Z670 u69 69)⟩,⟨(R u96 Z1559 96),Z5617,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R Z6600 u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3324,(R (R (R Z7185 u58 58) u74 74) u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,Z7364,(R u65 Z68 65)⟩,⟨Z991,Z5058,Z991,Z991⟩,⟨Z1818,(R (R Z6018 u58 58) u122 122),Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6814,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z314,Z3823,(R (R Z7488 u59 59) u61 61),Z314⟩,⟨Z1181,Z5185,Z1181,Z1181⟩,⟨Z1968,(R Z6213 u74 74),Z1968,Z1968⟩,⟨Z2776,(R Z6958 u61 61),Z2776,Z2776⟩⟩,⟨⟨(R Z559 u67 67),Z4822,(R Z7757 u59 59),(R Z559 u67 67)⟩,⟨(R Z1410 u89 89),Z5343,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u105 Z2122 105),Z6384,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R Z3100 u122 122),Z7085,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z721,Z4959,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5658,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2334 105),(R (R Z6664 u58 58) u122 122),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3375,(R Z7211 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z179,Z3639,(R Z7391 u61 61),Z179⟩,⟨Z1023,Z5076,Z1023,Z1023⟩,⟨Z1850,Z6070,Z1850,Z1850⟩,⟨(R u113 Z2603 113),(R (R Z6871 u58 58) u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3863,Z7535,Z353⟩,⟨(R u32 Z1219 32),Z5227,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1996,Z6239,Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7007 u59 59),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z613 u74 74),Z4880,(R Z7786 u61 61),(R Z613 u74 74)⟩,⟨(R u96 Z1450 96),Z5389,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨Z3193,(R Z7136 u61 61),Z3193,Z3193⟩⟩,⟨⟨Z766,Z4981,Z766,Z766⟩,⟨(R u96 Z1643 96),Z5712,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6706 u58 58) u61 61) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3425,(R (R Z7256 u61 61) u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z247,Z3672,Z7414,Z247⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5117,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6118,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6900 u61 61),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3886,(R (R (R Z7565 u58 58) u61 61) u122 122),Z404⟩,⟨(R u57 (R u25 Z1267 25) 57),Z5260,(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,⟨Z2019,(R Z6286 u59 59),Z2019,Z2019⟩,⟨Z2844,(R Z7038 u74 74),Z2844,Z2844⟩⟩,⟨⟨(R Z640 u9 9),Z4924,(R (R (R Z7816 u58 58) u61 61) u122 122),(R Z640 u9 9)⟩,⟨(R u32 Z1521 32),Z5524,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R (R Z6557 u58 58) u122 122),Z2240,Z2240⟩,⟨Z3264,Z7163,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4998,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5815,Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6743,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R (R Z7285 u59 59) u74 74),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3510,(R Z7319 u61 61),(R u1 Z38 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5031,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5966,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6783,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3763,Z7475,(R Z294 u69 69)⟩,⟨Z1138,Z5145,Z1138,Z1138⟩,⟨Z1948,(R Z6178 u74 74),Z1948,Z1948⟩,⟨Z2748,Z6936,Z2748,Z2748⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4775,(R Z7628 u59 59),(R (R Z533 u3 3) u9 9)⟩,⟨(R u25 Z1372 25),Z5303,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R u112 Z2061 112),(R Z6344 u59 59),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,(R Z7067 u61 61),Z3044,Z3044⟩⟩,⟨⟨Z678,Z4944,Z678,Z678⟩,⟨(R u32 Z1573 32),Z5623,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R (R Z6618 u58 58) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R Z7192 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3579,Z7371,Z152⟩,⟨Z1001,Z5062,Z1001,Z1001⟩,⟨Z1822,(R Z6034 u74 74),Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6842,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3827,Z7497,(R Z321 u3 3)⟩,⟨(R u85 Z1188 85),Z5196,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1972,(R Z6218 u74 74),Z1972,Z1972⟩,⟨Z2780,Z6992,Z2780,Z2780⟩⟩,⟨⟨(R Z564 u67 67),Z4839,(R Z7764 u59 59),(R Z564 u67 67)⟩,⟨(R u32 Z1414 32),Z5353,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R Z6391 u58 58) u122 122),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3141,(R (R Z7092 u58 58) u122 122),Z3141,Z3141⟩⟩,⟨⟨Z736,Z4968,Z736,Z736⟩,⟨(R u96 Z1605 96),Z5671,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u105 Z2340 105),(R Z6672 u61 61),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3392,(R Z7217 u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3645,(R (R (R Z7396 u58 58) u61 61) u122 122),Z187⟩,⟨Z1035,Z5084,Z1035,Z1035⟩,⟨Z1854,Z6086,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z6878 u58 58) u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3873,Z7540,Z360⟩,⟨(R u96 Z1235 96),Z5237,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2002,Z6258,Z2002,Z2002⟩,⟨Z2830,(R (R Z7013 u58 58) u122 122),Z2830,Z2830⟩⟩,⟨⟨Z618,Z4906,(R Z7792 u59 59),Z618⟩,⟨(R u96 Z1457 96),Z5413,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2218 105),(R (R Z6439 u58 58) u122 122),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3210 u122 122),(R Z7143 u59 59),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z772,Z4985,Z772,Z772⟩,⟨(R u96 Z1647 96),Z5728,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6713,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,(R Z7261 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z262,Z3684,Z7445,Z262⟩,⟨Z1112,Z5123,Z1112,Z1112⟩,⟨(R (R Z1897 u33 33) u53 53),Z6138,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2664,(R Z6904 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4738,Z7592,(R u105 (R u65 Z450 65) 105)⟩,⟨(R u25 Z1310 25),Z5264,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨Z2024,Z6294,Z2024,Z2024⟩,⟨Z2865,(R Z7044 u74 74),Z2865,Z2865⟩⟩,⟨⟨Z648,Z4928,(R (R Z7837 u58 58) u122 122),Z648⟩,⟨(R u32 Z1531 32),Z5547,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6562 u59 59),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7167 u58 58) u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5002,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5849,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6750 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,(R (R (R (R Z7291 u58 58) u61 61) u74 74) u122 122),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3530,Z7327,(R u1 Z42 1)⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨Z1797,Z5990,Z1797,Z1797⟩,⟨(R u112 Z2473 112),Z6793,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3799,Z7479,(R Z298 u69 69)⟩,⟨Z1154,Z5160,Z1154,Z1154⟩,⟨Z1954,(R Z6184 u74 74),Z1954,Z1954⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6943 u58 58) u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z539,Z4786,(R (R Z7738 u58 58) u122 122),Z539⟩,⟨Z1394,Z5309,Z1394,Z1394⟩,⟨(R u112 Z2070 112),Z6352,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3048 u121 121),Z7074,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z693,Z4948,Z693,Z693⟩,⟨(R u32 Z1577 32),Z5630,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,(R Z6623 u59 59),Z2310,Z2310⟩,⟨Z3337,(R (R (R Z7199 u58 58) u74 74) u122 122),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z158,Z3616,(R Z7375 u59 59),Z158⟩,⟨Z1014,Z5066,Z1014,Z1014⟩,⟨Z1832,Z6042,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6850,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z335,Z3831,Z7522,Z335⟩,⟨Z1192,Z5202,Z1192,Z1192⟩,⟨Z1976,(R (R (R Z6223 u58 58) u74 74) u122 122),Z1976,Z1976⟩,⟨(R Z2784 u117 117),(R (R Z6998 u58 58) u122 122),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z573,Z4860,(R (R Z7768 u59 59) u61 61),Z573⟩,⟨(R u32 Z1426 32),Z5359,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2158 u41 41),Z6414,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3154 u121 121),(R (R Z7104 u58 58) u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z740,Z4972,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5681,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R (R Z6690 u58 58) u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R (R Z7225 u59 59) u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3656,Z7402,(R Z191 u67 67)⟩,⟨Z1039,Z5097,Z1039,Z1039⟩,⟨Z1860,(R Z6098 u61 61),Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R (R Z6883 u59 59) u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z378,Z3877,(R (R Z7554 u58 58) u122 122),Z378⟩,⟨(R u96 Z1242 96),Z5243,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,Z6272,Z2009,Z2009⟩,⟨(R Z2834 u117 117),(R Z7025 u59 59),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z626,Z4910,Z7804,Z626⟩,⟨(R u85 Z1500 85),Z5439,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u105 Z2226 105),(R Z6446 u61 61),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R (R Z3234 u59 59) u61 61),(R (R Z7149 u58 58) u122 122),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z777,Z4989,Z777,Z777⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R Z6729 u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,(R Z7267 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z269,Z3713,(R Z7451 u59 59),Z269⟩,⟨(R Z1119 u21 21),Z5129,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6150,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2670,(R Z6911 u74 74),Z2670,Z2670⟩⟩,⟨⟨Z473,Z4743,(R (R Z7602 u58 58) u122 122),Z473⟩,⟨Z1321,Z5269,Z1321,Z1321⟩,⟨Z2028,Z6310,Z2028,Z2028⟩,⟨Z2887,(R Z7049 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z656,Z4932,(R (R Z7842 u59 59) u61 61),Z656⟩,⟨(R u32 Z1535 32),Z5581,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6578,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7172 u59 59) u61 61),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z922,Z5009,Z922,Z922⟩,⟨Z1752,Z5871,Z1752,Z1752⟩,⟨(R u112 Z2431 112),(R Z6756 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3488,Z7297,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3542,(R (R Z7359 u58 58) u122 122),(R u65 Z62 65)⟩,⟨(R (R Z986 u67 67) u81 81),Z5046,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6008,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),Z6802,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z304,Z3816,(R (R Z7483 u58 58) u122 122),Z304⟩,⟨(R u85 Z1175 85),Z5173,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1958,(R Z6202 u74 74),Z1958,Z1958⟩,⟨Z2771,Z6949,Z2771,Z2771⟩⟩,⟨⟨Z545,Z4791,(R (R Z7745 u58 58) u122 122),Z545⟩,⟨Z1406,Z5337,Z1406,Z1406⟩,⟨(R u112 Z2076 112),Z6370,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7079 u58 58) u122 122),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z706,Z4952,Z706,Z706⟩,⟨(R u32 Z1581 32),Z5643,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2328 105),Z6654,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3352,(R Z7206 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3620,(R Z7387 u61 61),(R Z163 u3 3)⟩,⟨Z1018,Z5070,Z1018,Z1018⟩,⟨Z1845,Z6050,Z1845,Z1845⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3859,(R (R Z7528 u58 58) u122 122),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1209 32),Z5217,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1989,Z6234,Z1989,Z1989⟩,⟨Z2796,Z7003,Z2796,Z2796⟩⟩,⟨⟨Z590,Z4866,(R Z7774 u59 59),Z590⟩,⟨(R u96 Z1440 96),Z5373,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2164 105),Z6426,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7131,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z747,Z4976,Z747,Z747⟩,⟨(R u32 Z1633 32),Z5702,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R Z6698 u61 61),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R Z7252 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3665,(R (R Z7408 u58 58) u122 122),(R u1 Z201 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5105,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1870,Z6106,Z1870,Z1870⟩,⟨Z2646,Z6893,Z2646,Z2646⟩⟩,⟨⟨Z385,Z3881,(R (R Z7561 u58 58) u122 122),Z385⟩,⟨Z1250,Z5253,Z1250,Z1250⟩,⟨Z2015,(R (R Z6281 u58 58) u122 122),Z2015,Z2015⟩,⟨(R Z2839 u117 117),(R (R (R Z7034 u58 58) u59 59) u122 122),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z633,Z4916,(R Z7810 u59 59),Z633⟩,⟨(R u85 Z1512 85),Z5480,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u105 Z2230 105),Z6546,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3255,Z7159,Z3255,Z3255⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4994,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5765,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z6738,Z2401,Z2401⟩,⟨Z3446,(R Z7279 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z285,Z3737,Z7457,Z285⟩,⟨(R u85 Z1125 85),Z5137,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1925,(R Z6162 u59 59),Z1925,Z1925⟩,⟨Z2674,(R (R Z6916 u61 61) u74 74),Z2674,Z2674⟩⟩,⟨⟨(R Z480 u9 9),Z4757,(R (R Z7609 u58 58) u122 122),(R Z480 u9 9)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5284,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2039 48),Z6330,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2892,Z7053,Z2892,Z2892⟩⟩,⟨⟨(R Z665 u69 69),Z4936,(R (R (R Z7846 u58 58) u59 59) u122 122),(R Z665 u69 69)⟩,⟨(R u96 Z1549 96),Z5594,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),(R (R Z6592 u58 58) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R Z7180 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R Z930 u81 81),Z5014,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1756,(R Z5887 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2435 112),(R (R Z6762 u59 59) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3495,(R Z7305 u59 59),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37280 ok37280)
