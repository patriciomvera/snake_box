import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s21117 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8043735265026314502172) (lf 1204363) (lf 1204363)) (node (lf 16308953235) (lf 1098966829831716886) (lf 16308953235) (lf 16308953235)) (lf 8120901717) (lf 2105593)) (node (node (lf 97316510998665) (lf 9297996777246626889772) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227824150619963546) (lf 17248583790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925349) (lf 3162443)) (node (node (lf 103364831715468) (lf 8043735281518988918842) (lf 103364831715468) (lf 103364831715468)) (node (lf 8412670172896167502018) (lf 1107994369112064070) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007368015970476) (lf 878304192522305566)) (node (node (lf 837765199746654346) (lf 91270270746662) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912858300559) (lf 13154680942) (lf 114912858300559) (lf 114912858300559)) (lf 2039929) (lf 9372026932528314974224))) (node (node (node (lf 13624254603) (lf 7600842271570151194654) (lf 13624254603) (lf 13624254603)) (node (lf 11437260579666835849238) (lf 1062938033081122842) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 51133398278219) (lf 3490065)) (node (node (lf 696349) (lf 7600896323561772761134) (lf 696349) (lf 696349)) (node (lf 12684992669) (lf 1157554860700041298) (lf 12684992669) (lf 12684992669)) (lf 15369543845) (lf 3318163)) (node (node (lf 855771900802154638) (lf 9298086866831360507980) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 107763146539022) (lf 13490512069) (lf 13490512069)) (lf 13577380161132188794928) (lf 981897981551394894)) (node (node (lf 103915460010125) (lf 141297580081178) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 7305676356389798494246) (lf 14027448521) (lf 14027448521)) (lf 140204713140459) (lf 9150666008041444212760))) (node (node (node (lf 112711552966797) (lf 9150422816960100646942) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 11007172718) (lf 3825639449) (lf 3825639449)) (lf 137453652033690) (lf 3359007)) (node (node (lf 10330573028833030774806) (lf 9150666020136072118318) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 1157560360539963508) (lf 12819226783) (lf 12819226783)) (lf 136355549610152) (lf 3506545)) (node (node (lf 125356406571173) (lf 9372062995410194464846) (lf 125356406571173) (lf 125356406571173)) (node (lf 129206509478091) (lf 747680008897871894) (lf 129206509478091) (lf 129206509478091)) (lf 139104664576213) (lf 7822122127965194256400)) (node (node (lf 105015105904783) (lf 137449759146106) (lf 105015105904783) (lf 105015105904783)) (node (lf 8929188018558074372242) (lf 909818391576526886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 114852675792889672658419804) (lf 8855148809891132719132))) (node (node (node (lf 113811198713999) (lf 9298140884738121613342) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624059232299) (lf 1157559255793827878) (lf 67624059232299) (lf 67624059232299)) (lf 8523603999) (lf 3359031)) (node (node (lf 102814874558603) (lf 9371864823832450269238) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548473) (lf 111061681373258) (lf 1548473) (lf 1548473)) (lf 139104396091627) (lf 3416479)) (node (node (lf 11342766217) (lf 9372063014101892137072) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082885) (lf 7748524308352129875994) (lf 114912724082885) (lf 114912724082885)) (lf 69827109511255) (lf 9371765723749927010320)) (node (node (lf 11879702697) (lf 90170759233558) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 945864780781600838) (lf 47834326425623) (lf 47834326425623)) (lf 69827243663423) (lf 6863008536317934354460)))) (node (node (node (node (lf 92919001391241) (lf 9298140883638609985564) (lf 92919001391241) (lf 92919001391241)) (node (lf 133053390684306) (lf 90170759266330) (lf 133053390684306) (lf 133053390684306)) (lf 8120901657) (lf 3350935)) (node (node (lf 7674638256168252850312) (lf 9150503889449974857772) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 141304022990970) (lf 8389107771) (lf 8389107771)) (lf 1925315) (lf 3293515)) (node (node (lf 34636696870927) (lf 8855419042361449857082) (lf 34636696870927) (lf 34636696870927)) (node (lf 1026937276964839618) (lf 13154680972) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826572574799) (lf 927848736896958504)) (node (node (lf 1053944579064422538) (lf 141301338144850) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 936862535504150670) (lf 108862657904710) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712130805) (lf 6862891440528599253016))) (node (node (node (lf 11476885643) (lf 9371729702649489375262) (lf 11476885643) (lf 11476885643)) (node (lf 16577405111) (lf 1107974029354909722) (lf 16577405111) (lf 16577405111)) (lf 52232909840411) (lf 3424537)) (node (node (lf 47832447000599) (lf 7600977388355065577518) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 1108000967859552338) (lf 4228341791) (lf 4228341791)) (lf 974919) (lf 3473761)) (node (node (lf 270361) (lf 8855419052257054507084) (lf 270361) (lf 270361)) (node (lf 13490512009) (lf 7305658328797149446158) (lf 13490512009) (lf 13490512009)) (lf 16443662547) (lf 1144052856904466556)) (node (node (lf 8707709976289488486564) (lf 93469294034986) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948557) (lf 945863685028069414) (lf 16174948557) (lf 16174948557)) (lf 138004481663163) (lf 6198817663272125448220))) (node (node (node (lf 918828892453707914) (lf 8043699237328807100446) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 765703206922960934) (lf 8120639513) (lf 8120639513)) (lf 8389369947) (lf 3506473)) (node (node (lf 7969822190145161576584) (lf 9372062977818008420398) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516157) (lf 91268861460518) (lf 516157) (lf 516157)) (lf 15906726059) (lf 3424633)) (node (node (lf 11678318759) (lf 9372081013107238862932) (lf 11678318759) (lf 11678318759)) (node (lf 129206375243915) (lf 909817295017689114) (lf 129206375243915) (lf 129206375243915)) (lf 139104933028021) (lf 9297861653864642740240)) (node (node (lf 855780697969082510) (lf 725164211931660302) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7852433491) (lf 9224317884044176670758) (lf 7852433491) (lf 7852433491)) (lf 114852675792886373586534460) (lf 6862945485923151052828))) (node (node (node (lf 783713206245908618) (lf 9372026940224896368670) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11585104751533025091626) (lf 891806195512819754) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 761945) (lf 3375425)) (node (node (lf 120407194820755) (lf 9298140897932261146678) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515697) (lf 137449960439930) (lf 1515697) (lf 1515697)) (lf 139104127639725) (lf 3539325)) (node (node (lf 12416524453) (lf 17247879201) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 107763280936998) (lf 114912724033677) (lf 114912724033677)) (lf 140204444672243) (lf 8043618164838932889616)) (node (node (lf 11879686289) (lf 1157518572789252118) (lf 11879686289) (lf 11879686289)) (lf 135804250415315) (lf 115457138711701987074490430) (lf 7527109337371195686940)))) (node (node (node (node (lf 92369178460297) (lf 6862945487022662680606) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443187381) (lf 1157518573057687578) (lf 16443187381) (lf 16443187381)) (lf 14564384921) (lf 3514795)) (node (node (lf 14161207443) (lf 8855419034664868462636) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 108862456578118) (lf 8389107757) (lf 8389107757)) (lf 2007269) (lf 3490125)) (node (node (lf 86441664369572614550798350) (lf 9298239979323086733370) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113263121064130) (lf 945847190608822310) (lf 113263121064130) (lf 113263121064130)) (lf 8523735087) (lf 981891932828155950)) (node (node (lf 97318390292645) (lf 134151224230004) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965263) (lf 1107996570014367818) (lf 7583965263) (lf 7583965263)) (lf 2056315) (lf 8043492068447412797464))) (node (node (node (lf 95117487743115) (lf 9371765731446508404766) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282290327) (lf 91270472278054) (lf 12282290327) (lf 12282290327)) (lf 67626072694811) (lf 3195163)) (node (node (lf 118209782161559) (lf 8855364992568851546158) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341871) (lf 1157559260491448428) (lf 8523341871) (lf 8523341871)) (lf 16712081609) (lf 3178861)) (node (node (lf 1319065) (lf 9372026965513663807564) (lf 1319065) (lf 1319065)) (node (lf 14027399305) (lf 107761669881870) (lf 14027399305) (lf 14027399305)) (lf 2023667) (lf 8043465042451602014224)) (node (node (lf 26941189349415) (lf 108862456823878) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 7453376409769309945894) (lf 16174948497) (lf 16174948497)) (lf 9372081034554964132026) (lf 6715326497336932417564))) (node (node (node (lf 43432789811215) (lf 8043708244528061857822) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 891803996489564198) (lf 16711622839) (lf 16711622839)) (lf 8389369933) (lf 3260715)) (node (node (lf 50029859676187) (lf 9371864822732938641460) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 747675612596191246) (lf 499761) (lf 499761)) (lf 1126029664986939562) (lf 3539321)) (node (node (lf 1333096279248805926) (lf 9298239994716249522262) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8634004080183119200394) (lf 1125990077131866138) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104664330421) (lf 9297870661063897497616)) (node (node (lf 3288719377) (lf 107762945212430) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771141) (lf 891820489767960618) (lf 134704738771141) (lf 134704738771141)) (lf 1153060609606975676) (lf 9297933718055750565916))) (node (node (node (lf 927837191354310794) (lf 8043618178033072422952) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16845873339) (lf 93469293789226) (lf 16845873339) (lf 16845873339)) (lf 1056849) (lf 3506497)) (node (node (lf 8043618172539944263826) (lf 9298276005921082507318) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105521) (lf 107763549143082) (lf 2105521) (lf 2105521)) (lf 139104396091565) (lf 3539327)) (node (node (lf 32438747504683) (lf 137449759055994) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697804) (lf 91270471860262) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136905775308983) (lf 9371864802941729341456)) (node (node (lf 16174686353) (lf 909815645481811990) (lf 16174686353) (lf 16174686353)) (lf 135804116066455) (lf 140754603131070) (lf 8043618171436002656284)))) (node (node (node (node (lf 900812294652559497) (lf 8043555122140730982430) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702591025317) (lf 909815645750247450) (lf 134702591025317) (lf 134702591025317)) (lf 16711885001) (lf 3375377)) (node (node (lf 237593) (lf 9372026947921477763116) (lf 237593) (lf 237593)) (node (lf 16980091067) (lf 945866983227408458) (lf 16980091067) (lf 16980091067)) (lf 15906676933) (lf 3293523)) (node (node (lf 105014031999119) (lf 9372026963314640552008) (lf 105014031999119) (lf 105014031999119)) (node (lf 1477229061658452038) (lf 891806194103533610) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 62129856946257) (lf 954870335869190202)) (node (node (lf 103915460059277) (lf 141304022499450) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965257) (lf 1126015366570393682) (lf 7583965257) (lf 7583965257)) (lf 69827243499579) (lf 9150503878454858579992))) (node (node (node (lf 112711552835723) (lf 7822257243650597011486) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651826838) (lf 141300533067846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 120410684874907) (lf 3375389)) (node (node (lf 963857191877664914) (lf 8855419035764380090414) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325179) (lf 135250735710318) (lf 17114325179) (lf 17114325179)) (lf 136355549839560) (lf 3408241)) (node (node (lf 125906229502117) (lf 9371927887421373104206) (lf 125906229502117) (lf 125906229502117)) (node (lf 181424653697099) (lf 1107975678353915926) (lf 181424653697099) (lf 181424653697099)) (lf 2007157) (lf 6715317483540607893520)) (node (node (lf 61026049777679) (lf 141303083008108) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 9002902911963730853926) (lf 185823505580115) (lf 185823505580115)) (lf 68727732084845) (lf 7600770212876601507868))) (node (node (node (lf 1216014783430770703) (lf 8043735266125826129950) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 1157540564095877158) (lf 12416524441) (lf 12416524441)) (lf 8523604059) (lf 3457325)) (node (node (lf 1270064576834289691) (lf 9372080995515052818484) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564861) (lf 91270472073254) (lf 1564861) (lf 1564861)) (lf 62129722466349) (lf 3309947)) (node (node (lf 11342766245) (lf 9298239996915272777818) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162635) (lf 747682207921127450) (lf 59928820162635) (lf 59928820162635)) (lf 9150688575524852891828) (lf 9297933711458680799248)) (node (node (lf 3288670225) (lf 141296774529038) (lf 3288670225) (lf 3288670225)) (node (lf 134154915848388) (lf 115461875155026) (lf 134154915848388) (lf 134154915848388)) (lf 69827243729007) (lf 8043564128240474112028))) (node (node (node (lf 10035389090458612408334) (lf 9297942734051098345516) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12550758555) (lf 1157562554597195818) (lf 12550758555) (lf 12550758555)) (lf 1777825) (lf 3424585)) (node (node (lf 6241361947) (lf 8043699252721969889338) (lf 6241361947) (lf 6241361947)) (node (lf 1630403) (lf 909835985507401798) (lf 1630403) (lf 1630403)) (lf 139104127393965) (lf 878288799225069596)) (node (node (lf 102816082665643) (lf 88520753479702) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 107763549372458) (lf 43435743043599) (lf 43435743043599)) (lf 1144050661371822262) (lf 8855419019271705673744)) (node (node (lf 12550840467) (lf 1062938032812687382) (lf 12550840467) (lf 12550840467)) (lf 1108004270018969750) (lf 1056889) (lf 9371783744745506291740))))) (node (node (node (node (node (lf 1597579) (lf 8043744272225569259548) (lf 1597579) (lf 1597579)) (node (lf 16308986003) (lf 1157559254720086038) (lf 16308986003) (lf 16308986003)) (lf 5973385241) (lf 2105585)) (node (node (lf 114908697043081) (lf 9371783753541599313964) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124085) (lf 141303620337780) (lf 4094124085) (lf 4094124085)) (lf 1990885) (lf 3195211)) (node (node (lf 17044242358287) (lf 8043744288718243676218) (lf 17044242358287) (lf 17044242358287)) (node (lf 954875284611965122) (lf 1126008767621578822) (lf 954875284611965122) (lf 954875284611965122)) (lf 9298240007367613317292) (lf 963877533244899358)) (node (node (lf 1053944579064430763) (lf 13154656392) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912858267791) (lf 135253084897398) (lf 114912858267791) (lf 114912858267791)) (lf 113643749955258445950812216) (lf 9298275985030361579536))) (node (node (node (lf 10403045515) (lf 8043564129339985739806) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544570728470) (lf 88521021702170) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 51133398212635) (lf 3522833)) (node (node (lf 1237015) (lf 8043618181331607306286) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 115459526344786) (lf 16980091053) (lf 16980091053)) (lf 974959) (lf 3375457)) (node (node (lf 1318945) (lf 9371873843126332932172) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 1107975677817045006) (lf 110514274869385) (lf 110514274869385)) (lf 1153054011597390000) (lf 1080983770423492698)) (node (node (lf 130304812884133) (lf 11007172748) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948559) (lf 765703203500408870) (lf 16174948559) (lf 16174948559)) (lf 139105067163867) (lf 9372026936926361485336))) (node (node (node (lf 774704907479523466) (lf 9297996769550045495326) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639541) (lf 17248321646) (lf 8120639541) (lf 8120639541)) (lf 137453651968154) (lf 3490079)) (node (node (lf 119307280507017) (lf 9298239972726016966702) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 1126035157578367094) (lf 17114325167) (lf 17114325167)) (lf 1117024664285675688) (lf 3539313)) (node (node (lf 1368103) (lf 9372081009808703979598) (lf 1368103) (lf 1368103)) (node (lf 113813212455051) (lf 9076545764274534137878) (lf 113813212455051) (lf 113813212455051)) (lf 134706483601589) (lf 7895909104260166680592)) (node (node (lf 7010555477762724118670) (lf 141304022532218) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8929206032956583854226) (lf 9224281855247157641254) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 114852675792889672658419772) (lf 9150296715071022415900))) (node (node (node (lf 113810124955787) (lf 9371927861033094037534) (lf 113810124955787) (lf 113810124955787)) (node (lf 67624059232283) (lf 1107976778603741222) (lf 67624059232283) (lf 67624059232283)) (lf 778333) (lf 3359035)) (node (node (lf 120407060603019) (lf 9371873831031705026614) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548465) (lf 115459727884370) (lf 1548465) (lf 1548465)) (lf 132507057873101) (lf 3441021)) (node (node (lf 97318121808009) (lf 9372081028500401651824) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871749) (lf 9224263834251578359834) (lf 130305886871749) (lf 130305886871749)) (lf 66528440148023) (lf 7527109330774125920272)) (node (node (lf 11879702673) (lf 141298251251734) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003799) (lf 9224317901636362715206) (lf 65426781003799) (lf 65426781003799)) (lf 69826975227999) (lf 8043600157037493141532)))) (node (node (node (node (lf 110511187435657) (lf 9371927859933582409756) (lf 110511187435657) (lf 110511187435657)) (node (lf 133053390700690) (lf 747686059164614682) (lf 133053390700690) (lf 133053390700690)) (lf 14564384981) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 9371864818334892130348) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 909835987185123398) (lf 4094074909) (lf 4094074909)) (lf 1990851) (lf 3342667)) (node (node (lf 52228882915343) (lf 9150566947541339553850) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 108862658150470) (lf 1630279) (lf 1630279)) (lf 69826572574767) (lf 954870334929666092)) (node (node (lf 1417261) (lf 141303082975340) (lf 1417261) (lf 1417261)) (node (lf 114363102478478) (lf 1107994370991112262) (lf 114363102478478) (lf 114363102478478)) (lf 16712130777) (lf 8043483061248158040088))) (node (node (node (lf 13624369291) (lf 6862999530218191224862) (lf 13624369291) (lf 13624369291)) (node (lf 12819292327) (lf 1157560354500165658) (lf 12819292327) (lf 12819292327)) (lf 67626341195803) (lf 3473689)) (node (node (lf 1252047979033116695) (lf 8855355985369596788782) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341883) (lf 1157560358258262098) (lf 8523341883) (lf 8523341883)) (lf 974887) (lf 3490145)) (node (node (lf 270353) (lf 9298140910026889052236) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 7453232281387094294542) (lf 14027399365) (lf 14027399365)) (lf 2007283) (lf 5756068777307456864272)) (node (node (lf 8707709976289488486540) (lf 141298653823018) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 107763280494630) (lf 14027432081) (lf 14027432081)) (lf 9372081034555501134042) (lf 6346391615862070296604))) (node (node (node (lf 918828892453732493) (lf 8855355976573503766558) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 1157518573862993958) (lf 12416639157) (lf 12416639157)) (lf 6241869853) (lf 3522857)) (node (node (lf 972878685320454280) (lf 9372080992216517935150) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516153) (lf 13154484360) (lf 516153) (lf 516153)) (lf 16846250187) (lf 3449251)) (node (node (lf 12215189671) (lf 9298140915524447191126) (lf 12215189671) (lf 12215189671)) (node (lf 129207314800843) (lf 945846092036718618) (lf 129207314800843) (lf 129207314800843)) (lf 136905641074869) (lf 9371648630159615164432)) (node (node (lf 855780697969049742) (lf 1157509776159227918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311307530437) (lf 1098969576329035814) (lf 119311307530437) (lf 119311307530437)) (lf 139105067245805) (lf 8043537106642709839900))) (node (node (node (lf 927828394321764490) (lf 9298275992726942973982) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11585104751533025091610) (lf 1157536166317735978) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 761937) (lf 3408193)) (node (node (lf 120409073868939) (lf 9371927874227233570870) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515681) (lf 107763280707622) (lf 1515681) (lf 1515681)) (lf 139104396091621) (lf 3359103)) (node (node (lf 11342749833) (lf 134151224172660) (lf 11342749833) (lf 11342749833)) (node (lf 130305886822541) (lf 891803996690890790) (lf 130305886822541) (lf 130305886822541)) (lf 136905775538391) (lf 9297996761853464100880)) (node (node (lf 16174686381) (lf 107762945277974) (lf 16174686381) (lf 16174686381)) (lf 135804116164807) (lf 140204578889919) (lf 7600896313666168111132)))) (node (node (node (node (lf 109961364504713) (lf 8043537107742221467678) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685058213) (lf 107762945310746) (lf 12685058213) (lf 12685058213)) (lf 14564368585) (lf 3547567)) (node (node (lf 1269907) (lf 9298140892434703007788) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 141300532625478) (lf 8389107741) (lf 8389107741)) (lf 1876165) (lf 3539277)) (node (node (lf 86441664369572614550765582) (lf 9372026955618059157562) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661167575234) (lf 91268861247526) (lf 117661167575234) (lf 117661167575234)) (lf 69826438094895) (lf 927848737836482614)) (node (node (lf 103915460059301) (lf 141303619846260) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465169) (lf 1126010968523882570) (lf 5436465169) (lf 5436465169)) (lf 69827377979483) (lf 7600842268271616311320))) (node (node (node (lf 112709673787531) (lf 7379535385880762466334) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577388711) (lf 141298385584166) (lf 16577388711) (lf 16577388711)) (lf 67626072629275) (lf 3277083)) (node (node (lf 118208171532435) (lf 9150512897748741242926) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 1157560360003092588) (lf 8523341855) (lf 8523341855)) (lf 16712081577) (lf 3285391)) (node (node (lf 1319057) (lf 9298276018015710412876) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 747687708163620886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846315731) (lf 5829873768000938803216)) (node (node (lf 25841409253391) (lf 111061480079434) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 7748524314949199642662) (lf 1728595) (lf 1728595)) (lf 9298289549712696230074) (lf 6862900449926877265948))) (node (node (node (lf 43433863553039) (lf 8855364983772758523934) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 1157533967026012198) (lf 12416622761) (lf 12416622761)) (lf 8389369885) (lf 3309867)) (node (node (lf 50031738724379) (lf 9298140896832749518900) (lf 50031738724379) (lf 50031738724379)) (node (lf 466993) (lf 747680010642702358) (lf 466993) (lf 466993)) (lf 1941613) (lf 3187075)) (node (node (lf 162731479400489) (lf 9372026971011221946454) (lf 162731479400489) (lf 162731479400489)) (node (lf 8634058123378647646346) (lf 7305658335394219212826) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9298276040563618513108) (lf 9371657637358869921808)) (node (node (lf 7583703087) (lf 891801246435426318) (lf 7583703087) (lf 7583703087)) (node (lf 118761551708356) (lf 107763548930090) (lf 118761551708356) (lf 118761551708356)) (lf 1153060609606910140) (lf 9371720694350722990108))) (node (node (node (lf 1187857) (lf 9372080988917983051816) (lf 1187857) (lf 1187857)) (node (lf 12819325099) (lf 141298653577258) (lf 12819325099) (lf 12819325099)) (lf 106390194915959185433296928) (lf 3522881)) (node (node (lf 8043618172539944263818) (lf 9372062982216054931510) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105505) (lf 891806193835098154) (lf 2105505) (lf 2105505)) (lf 132507057627309) (lf 981891930814890000)) (node (node (lf 163830319906859) (lf 10805674120) (lf 163830319906859) (lf 163830319906859)) (node (lf 1062963875027648652) (lf 1098969579550310438) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 140204310421719) (lf 8043708236831480463376)) (node (node (lf 12550856885) (lf 1157536164975558678) (lf 12550856885) (lf 12550856885)) (lf 1108004270019068102) (lf 2105473) (lf 8855274910680699322396)))) (node (node (node (node (lf 9597722763) (lf 8855211861385427648542) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 1157536165243994138) (lf 134702859460773) (lf 134702859460773)) (lf 14564270233) (lf 3408145)) (node (node (lf 3557007385) (lf 9298276000423524368428) (lf 3557007385) (lf 3557007385)) (node (lf 12685058221) (lf 111061479833674) (lf 12685058221) (lf 12685058221)) (lf 15906676901) (lf 3342675)) (node (node (lf 720663361889681550) (lf 9372081006510169096264) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 180325813190729) (lf 108864805634118) (lf 180325813190729) (lf 180325813190729)) (lf 62129856946225) (lf 981891933633462330)) (node (node (lf 130303739125901) (lf 141296774774798) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436416017) (lf 135250937036910) (lf 5436416017) (lf 5436416017)) (lf 1702428837122097210) (lf 9371864807339775852568))) (node (node (node (lf 95118293082253) (lf 7896044219945569435678) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655849) (lf 141300801503306) (lf 3825655849) (lf 3825655849)) (lf 138003407855771) (lf 3391773)) (node (node (lf 963870386419859607) (lf 9150566940944269787182) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292335) (lf 141303753916526) (lf 12819292335) (lf 12819292335)) (lf 136355549839528) (lf 3441009)) (node (node (lf 98967590600869) (lf 9150666037728258162766) (lf 98967590600869) (lf 98967590600869)) (node (lf 181425459003467) (lf 1125990076863430678) (lf 181425459003467) (lf 181425459003467)) (lf 68727597867093) (lf 6862891436130552741904)) (node (node (lf 97318524510351) (lf 17248125038) (lf 97318524510351) (lf 97318524510351)) (node (lf 185823505596499) (lf 9076689888258703278118) (lf 185823505596499) (lf 185823505596499)) (lf 68727732084797) (lf 7822131141761518780444))) (node (node (node (lf 96216999387275) (lf 8043744273325080887326) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 1157554857747251238) (lf 16711622825) (lf 16711622825)) (lf 6376087583) (lf 3506477)) (node (node (lf 87421711769747) (lf 8043618185729653817398) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564849) (lf 93469495328810) (lf 1564849) (lf 1564849)) (lf 68726792233005) (lf 3342715)) (node (node (lf 97318121824393) (lf 9372026973210245202010) (lf 97318121824393) (lf 97318121824393)) (node (lf 59929625469003) (lf 9224119719063502241818) (lf 59929625469003) (lf 59929625469003)) (lf 9298276040562678857908) (lf 8043564121643404345360)) (node (node (lf 7583703081) (lf 1157562552718147598) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 135253084520558) (lf 1761367) (lf 1761367)) (lf 69827243728991) (lf 9371729701549977747484))) (node (node (node (lf 1225023082331373585) (lf 9371729710346070769708) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 16845856939) (lf 141301338636370) (lf 16845856939) (lf 16845856939)) (lf 2105553) (lf 3457353)) (node (node (lf 10478164998020239958042) (lf 9298077849736501100602) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 1062958372838277190) (lf 1663171) (lf 1663171)) (lf 9298240007368016167116) (lf 878304192388087836)) (node (node (lf 102815948431499) (lf 141297311612950) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556239) (lf 108864805830726) (lf 61028197556239) (lf 61028197556239)) (lf 1117028513516011702) (lf 9298140877041540218896)) (node (node (lf 16308936851) (lf 1157554856673509398) (lf 16308936851) (lf 16308936851)) (lf 1108003719927611542) (lf 1056881) (lf 8043699236229295472668))))) (node (node (node (node (node (lf 1597587) (lf 8855419025868775440412) (lf 1597587) (lf 1597587)) (node (lf 133053390700724) (lf 1157560354231730198) (lf 133053390700724) (lf 133053390700724)) (lf 8120901705) (lf 3187075)) (node (node (lf 7674566190327676371080) (lf 7600977387255553949740) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 141303754555510) (lf 4094124077) (lf 4094124077)) (lf 1876163) (lf 3244363)) (node (node (lf 34636696870935) (lf 9298122885732774887482) (lf 34636696870935) (lf 34636696870935)) (node (lf 1026932878649893058) (lf 747680010911137814) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8523751535) (lf 981891931754414110)) (node (node (lf 1053937981860438154) (lf 17248583816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 113813078204559) (lf 137452108152954) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710259286072) (lf 9372080975723843518480))) (node (node (node (lf 11476787339) (lf 8855220868584682405918) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 141297579835418) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 67626206978075) (lf 3211543)) (node (node (lf 30238650343447) (lf 9297996778346138517550) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 141301337931858) (lf 4228341815) (lf 4228341815)) (lf 909383) (lf 3408225)) (node (node (lf 270367) (lf 9371900864724097204300) (lf 270367) (lf 270367)) (node (lf 14027399367) (lf 1125990076326559758) (lf 14027399367) (lf 14027399367)) (lf 16577896691) (lf 1144034165206794330)) (node (node (lf 130303739076749) (lf 17248321676) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 891820489499525158) (lf 14027448465) (lf 14027448465)) (lf 139105067163835) (lf 9298275989428408090648))) (node (node (node (lf 918820095555379338) (lf 9371783745845017919518) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825541145) (lf 141303620075636) (lf 3825541145) (lf 3825541145)) (lf 6241869909) (lf 3375401)) (node (node (lf 828750302635278472) (lf 9372026949020989390894) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325151) (lf 1157562559697469558) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3252619)) (node (node (lf 30239724216359) (lf 9298140914424935563348) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 747687708432056346) (lf 129207314784459) (lf 129207314784459)) (lf 139104933028069) (lf 8043483056850111528976)) (node (node (lf 855780697969082534) (lf 725162012908371982) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8929206034056095482002) (lf 945847188595556390) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792889672658288700) (lf 9297870667660967264284))) (node (node (node (lf 113811198697611) (lf 9150666011339979096094) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638576050203) (lf 1157560355305472038) (lf 34638576050203) (lf 34638576050203)) (lf 778329) (lf 3522875)) (node (node (lf 120409073885339) (lf 9371900852629469298742) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 11006967918) (lf 1548449) (lf 1548449)) (lf 132507057873069) (lf 3473789)) (node (node (lf 11879653541) (lf 9372081032898448162936) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 909811794506760218) (lf 112713566560397) (lf 112713566560397)) (lf 8523800631) (lf 7600896307069098344464)) (node (node (lf 16174686383) (lf 1157516373765963798) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 1107994367904038982) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894) (lf 9371765730346996776988)))) (node (node (node (node (lf 110512261177481) (lf 9372026939125384740892) (lf 110512261177481) (lf 110512261177481)) (node (lf 1387172460931514421) (lf 1157516374034399258) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 14564384969) (lf 3449251)) (node (node (lf 10403111059) (lf 8855364991469339918380) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 1157540566243360838) (lf 8389107765) (lf 8389107765)) (lf 133056612303042) (lf 3391821)) (node (node (lf 52231030431771) (lf 9298140900131284402234) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 11007000686) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 62129856700463) (lf 927848737299611694)) (node (node (lf 11068532865974057410602) (lf 10805641326) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114363102445710) (lf 945866983428735050) (lf 114363102445710) (lf 114363102445710)) (lf 16712130745) (lf 6420178589958019465240))) (node (node (node (lf 13624500363) (lf 8043591150937750011934) (lf 13624500363) (lf 13624500363)) (node (lf 12819292311) (lf 1125988427864424474) (lf 12819292311) (lf 12819292311)) (lf 67626072694859) (lf 3490073)) (node (node (lf 100615582834835) (lf 9371864819434403758126) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 1157562557281550418) (lf 4228309039) (lf 4228309039)) (lf 581671) (lf 3514795)) (node (node (lf 1319071) (lf 9371927886321861476428) (lf 1319071) (lf 1319071)) (node (lf 14564270277) (lf 747675610851360782) (lf 14564270277) (lf 14564270277)) (lf 16846348531) (lf 6862873421732043227152)) (node (node (lf 8707709976289488437388) (lf 13154656396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948553) (lf 1098986072358944806) (lf 16174948553) (lf 16174948553)) (lf 9372081034555501134010) (lf 6420178592157042720796))) (node (node (node (lf 1171471) (lf 9150503881753393463326) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 107763280912422) (lf 12416639145) (lf 12416639145)) (lf 8389369941) (lf 3162411)) (node (node (lf 1269787) (lf 9371765743541136310324) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 108861047504966) (lf 516145) (lf 516145)) (lf 16846250155) (lf 3473785)) (node (node (lf 12215238823) (lf 9371927891819419615318) (lf 12215238823) (lf 12215238823)) (node (lf 129207314768011) (lf 90170289143834) (lf 129207314768011) (lf 129207314768011)) (lf 139104664461525) (lf 6862900443329807499280)) (node (node (lf 855780147877691534) (lf 747686058359308302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 1107976775717994534) (lf 134704738771155) (lf 134704738771155)) (lf 139105067245757) (lf 6862963500321660567580))) (node (node (node (lf 927837190414786698) (lf 9372080983420424912926) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107371) (lf 1157540564364312618) (lf 12685107371) (lf 12685107371)) (lf 1056857) (lf 3440961)) (node (node (lf 6862900449933387776138) (lf 9150666024534118629430) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105529) (lf 891803994811842598) (lf 2105529) (lf 2105529)) (lf 132507057823917) (lf 3383707)) (node (node (lf 6789194545579406164104) (lf 141303753916449) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1062963875027697860) (lf 909818395200405542) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 140204444672215) (lf 9371783738148436525072)) (node (node (lf 11879653521) (lf 141300398735382) (lf 11879653521) (lf 11879653521)) (lf 118211661586583) (lf 1153061709118619838) (lf 7822257242551085383708)))) (node (node (node (node (lf 109962438246537) (lf 6862963501421172195358) (lf 109962438246537) (lf 109962438246537)) (node (lf 16443220149) (lf 891801247240732698) (lf 16443220149) (lf 16443220149)) (lf 16711885013) (lf 3383707)) (node (node (lf 14161240211) (lf 9371927868729675431980) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 1107994370789785670) (lf 12685107381) (lf 12685107381)) (lf 1876133) (lf 3227987)) (node (node (lf 87421577519247) (lf 9298276008120105762874) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570228418) (lf 1107976777194455078) (lf 117661570228418) (lf 117661570228418)) (lf 13503584177088541343790) (lf 963877534855512118)) (node (node (lf 95119232770189) (lf 135250735857782) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 115459727671378) (lf 7583965261) (lf 7583965261)) (lf 69827377979451) (lf 9371765728147973521432))) (node (node (node (lf 95118293049483) (lf 7527109338470707314718) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577388695) (lf 13154680993) (lf 16577388695) (lf 16577388695)) (lf 104576584825608357357961242) (lf 3293467)) (node (node (lf 118209782210711) (lf 9298086850338686091310) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325111) (lf 1126029660020228204) (lf 12819325111) (lf 12819325111)) (lf 16174882985) (lf 3309935)) (node (node (lf 99517413531813) (lf 9372062994310682837068) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 107763146604566) (lf 1663051) (lf 1663051)) (lf 2056435) (lf 6346382602065745772560)) (node (node (lf 61026049810471) (lf 141300801306698) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 8707755006783841157158) (lf 50033618231379) (lf 50033618231379)) (lf 9372076526007534436538) (lf 7379409283991684235292))) (node (node (node (lf 43433863667727) (lf 9298086841542593069086) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 909818394999078950) (lf 12416622745) (lf 12416622745)) (lf 6376087639) (lf 3326251)) (node (node (lf 50031738740763) (lf 9372026952319524274228) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056817) (lf 90170289356826) (lf 1056817) (lf 1056817)) (lf 68727060930637) (lf 3219847)) (node (node (lf 101716168335525) (lf 9298276023513268551766) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634058124478159274122) (lf 7453232287984164061210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9298276040563618513076) (lf 6862963493724590800912)) (node (node (lf 3288702993) (lf 1157554856136638478) (lf 3288702993) (lf 3288702993)) (node (lf 134154915848402) (lf 9076689890457726533674) (lf 134154915848402) (lf 134154915848402)) (lf 1153060609204256956) (lf 6862972507520915324956))) (node (node (node (lf 1225005489071464462) (lf 7600842279266732589100) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12819325083) (lf 1157559256062263338) (lf 12819325083) (lf 12819325083)) (lf 1777873) (lf 3547567)) (node (node (lf 1286173) (lf 9372080996614564446262) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 13154451566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104127590605) (lf 954870333587488792)) (node (node (lf 163831125213227) (lf 17248125064) (lf 163831125213227) (lf 163831125213227)) (node (lf 1695823) (lf 1107976778805067814) (lf 1695823) (lf 1695823)) (lf 140204310192311) (lf 8855364976076177129488)) (node (node (lf 12282405011) (lf 945844442500841494) (lf 12282405011) (lf 12282405011)) (lf 972895731106496662) (lf 1056895) (lf 9150422815860589019164)))) (node (node (node (node (lf 10403029131) (lf 9371720695450234617886) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675520925860) (lf 945844442769276954) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16711884953) (lf 3440913)) (node (node (lf 5704491033) (lf 9372080991117006307372) (lf 5704491033) (lf 5704491033)) (node (lf 12685058205) (lf 141300801060938) (lf 12685058205) (lf 12685058205)) (lf 16443547845) (lf 3359067)) (node (node (lf 855771900802187414) (lf 8855365009061525962828) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 114912455614661) (lf 108861047291974) (lf 114912455614661) (lf 114912455614661)) (lf 111225898279995991998988336) (lf 1144026468625399884)) (node (node (lf 97318390243469) (lf 88520753512470) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 1126035157779693686) (lf 7583965201) (lf 7583965201)) (lf 1702429936633724986) (lf 9298140881439586730008))) (node (node (node (lf 112710479126669) (lf 8043618172535514284062) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 141301338374226) (lf 3825655833) (lf 3825655833)) (lf 137453652033738) (lf 3473693)) (node (node (lf 963870386419851410) (lf 9298140893534214635566) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292319) (lf 137449758998638) (lf 12819292319) (lf 12819292319)) (lf 131956697792680) (lf 3457393)) (node (node (lf 125355869667493) (lf 9298239990318203011150) (lf 125355869667493) (lf 125355869667493)) (node (lf 181425459019851) (lf 7305658333195195957270) (lf 181425459019851) (lf 181425459019851)) (lf 68727597867061) (lf 7526974222785304559632)) (node (node (lf 97318524477583) (lf 141303619879028) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410953392339) (lf 9224263840848648126502) (lf 120410953392339) (lf 120410953392339)) (lf 68727329366109) (lf 7895918118056491204636))) (node (node (node (lf 113809185431691) (lf 8855419026968287068190) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 91270270533670) (lf 16711622809) (lf 16711622809)) (lf 8523604055) (lf 3522861)) (node (node (lf 102814874558611) (lf 9297996782744185028662) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564833) (lf 13154680968) (lf 1564833) (lf 1564833)) (lf 1639378441600868428) (lf 3375485)) (node (node (lf 11879653543) (lf 9372081016405773746266) (lf 11879653543) (lf 11879653543)) (node (lf 12249124504285802504266) (lf 909834887203733530) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 2023543) (lf 6862999522521609830416)) (node (node (lf 7583703057) (lf 725164212468531222) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 7748542346939895201862) (lf 48934106587159) (lf 48934106587159)) (lf 69827243728959) (lf 6862999529118679597084))) (node (node (node (lf 79724190736521) (lf 9371765739143089799212) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845856923) (lf 141303083466860) (lf 16845856923) (lf 16845856923)) (lf 1712289) (lf 3490121)) (node (node (lf 103364831715482) (lf 9371864826031473524794) (lf 103364831715482) (lf 103364831715482)) (node (lf 1728707) (lf 108860778856518) (lf 1728707) (lf 1728707)) (lf 9298240007368016167084) (lf 954870333855924252)) (node (node (lf 129205167038635) (lf 88521021915162) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197523471) (lf 111063829086282) (lf 61028197523471) (lf 61028197523471)) (lf 1144050661371592886) (lf 9371927853336512643088)) (node (node (lf 12550856851) (lf 88520753266710) (lf 12550856851) (lf 12550856851)) (lf 8120901719) (lf 2105599) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 13020315786) (lf 9150566931048665137180) (lf 13020315786) (lf 13020315786)) (node (lf 133053122248850) (lf 1125988427595989014) (lf 133053122248850) (lf 133053122248850)) (lf 5973286937) (lf 3252619)) (node (node (lf 7674638256168252850316) (lf 8043699245025388494892) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 137452108128378) (lf 4094124061) (lf 4094124061)) (lf 1990891) (lf 3260747)) (node (node (lf 52228882915351) (lf 9371909862027747311674) (lf 52228882915351) (lf 52228882915351)) (node (lf 1026937276696404162) (lf 91270472106022) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7584210991) (lf 1080971123556745246)) (node (node (lf 1053944578930204810) (lf 108862456791110) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114363102478534) (lf 909835987386449990) (lf 114363102478534) (lf 114363102478534)) (lf 13872528070710125068344) (lf 5829873772398985314328))) (node (node (node (lf 13624270987) (lf 9297942726354516951070) (lf 13624270987) (lf 13624270987)) (node (lf 12416639143) (lf 1098966830100152346) (lf 12416639143) (lf 12416639143)) (lf 52232909905947) (lf 3408153)) (node (node (lf 47830836387863) (lf 9371783754641110941742) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 1157559258746617938) (lf 4228341807) (lf 4228341807)) (lf 909351) (lf 3440993)) (node (node (lf 270365) (lf 9150548943038434689100) (lf 270365) (lf 270365)) (node (lf 14564270279) (lf 882796795959492622) (lf 14564270279) (lf 14564270279)) (lf 16846332147) (lf 1144046259834699888)) (node (node (lf 6936768500368374268044) (lf 91270270779430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432137) (lf 909834888009039910) (lf 14027432137) (lf 14027432137)) (lf 140204578791611) (lf 9372080980121890029592))) (node (node (node (lf 918828891648401546) (lf 8043681222930297585694) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 141303754293366) (lf 8120639529) (lf 8120639529)) (lf 6241869901) (lf 3424553)) (node (node (lf 972878685320454294) (lf 9298276001523035996206) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9371806279240076607646) (lf 11007000712) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15906726091) (lf 3408249)) (node (node (lf 100617059377319) (lf 9372026969911710318676) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 107763146637338) (lf 120410282221707) (lf 120410282221707)) (lf 139104933028053) (lf 8855139796094808195088)) (node (node (lf 792729753094504590) (lf 1157507577135939598) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1744981) (lf 9076743931454231822374) (lf 1744981) (lf 1744981)) (lf 114852675792889672121417788) (lf 9371657643955939688476))) (node (node (node (lf 113811198828687) (lf 9298239963929923944478) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924883483) (lf 107763549347882) (lf 67623924883483) (lf 67623924883483)) (lf 778321) (lf 3350935)) (node (node (lf 102815008776339) (lf 9371909859828724056118) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105533) (lf 135250937184374) (lf 2105533) (lf 2105533)) (lf 139104127639757) (lf 3506557)) (node (node (lf 101716168319113) (lf 88521021857818) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 765703207124287526) (lf 130305886871693) (lf 130305886871693)) (lf 69826975031351) (lf 7822257235954015617040)) (node (node (lf 11879686313) (lf 765700457405693974) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 1108000964973805650) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711704186097745982) (lf 7379535384781250838556)))) (node (node (node (node (lf 110512261243017) (lf 9372080982320913285148) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622757) (lf 765700457674129434) (lf 12416622757) (lf 12416622757)) (lf 16711885015) (lf 3482023)) (node (node (lf 1237139) (lf 9371873825534146887724) (lf 1237139) (lf 1237139)) (node (lf 4094009373) (lf 1157554859894734918) (lf 4094009373) (lf 4094009373)) (lf 1941733) (lf 3457357)) (node (node (lf 86441664369572614550798358) (lf 9371927876426256826426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 891803995080278054) (lf 118211393167559) (lf 118211393167559)) (lf 8523735119) (lf 954870335063883822)) (node (node (lf 1351139265865973805) (lf 17248092270) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 113813011087502) (lf 111061681160266) (lf 113813011087502) (lf 113813011087502)) (lf 9445854497302812229816) (lf 6862900447727854010392))) (node (node (node (lf 7453250302387237781643) (lf 8043600158137004769310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577454263) (lf 1157562553523453978) (lf 16577454263) (lf 16577454263)) (lf 50033349713947) (lf 3522841)) (node (node (lf 118207768879251) (lf 8043708253324154880046) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228309023) (lf 141303082762348) (lf 4228309023) (lf 4228309023)) (lf 16711983305) (lf 3539297)) (node (node (lf 1319069) (lf 9150666036628746534988) (lf 1319069) (lf 1319069)) (node (lf 13490495625) (lf 882798994982780942) (lf 13490495625) (lf 13490495625)) (lf 16577880275) (lf 7600743184681767469072)) (node (node (lf 1433647) (lf 17248583820) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 1126007670123216934) (lf 14027399313) (lf 14027399313)) (lf 9372081034555501002938) (lf 6641539521041959993372))) (node (node (node (lf 25840603766799) (lf 9371864810638310735902) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 141300398866470) (lf 12416639129) (lf 12416639129)) (lf 6241820701) (lf 3244331)) (node (node (lf 32437673631771) (lf 8043618184630142189620) (lf 32437673631771) (lf 32437673631771)) (node (lf 499769) (lf 9396355182) (lf 499769) (lf 499769)) (lf 15772246187) (lf 3506553)) (node (node (lf 162730942472230) (lf 9150666042126304673878) (lf 162730942472230) (lf 162730942472230)) (node (lf 8043708269824413548682) (lf 1107975678622351386) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 139104664461493) (lf 8043492064049366286352)) (node (node (lf 3288719401) (lf 1157516373229092878) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319301) (lf 1125991174495911974) (lf 134704470319301) (lf 134704470319301)) (lf 139105067180221) (lf 8043555121041219354652))) (node (node (node (lf 927837191354318991) (lf 9371765736944066543656) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107355) (lf 1157554858015686698) (lf 12685107355) (lf 12685107355)) (lf 729121) (lf 3473729)) (node (node (lf 8043492070650799079562) (lf 9372026953419035902006) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1450145) (lf 91268592812070) (lf 1450145) (lf 1450145)) (lf 139104396091597) (lf 3506559)) (node (node (lf 1400875) (lf 141304022384673) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 945847192219435046) (lf 936861435992506508) (lf 936861435992506508)) (lf 140204444672183) (lf 8043699229632225706000)) (node (node (lf 16174686377) (lf 1157533965952270358) (lf 16174686377) (lf 16174686377)) (lf 135804116164759) (lf 140754603163838) (lf 7896044218846057807900)))) (node (node (node (node (lf 109962438312073) (lf 7527046288075924013086) (lf 109962438312073) (lf 109962438312073)) (node (lf 16443154597) (lf 1157533966220705818) (lf 16443154597) (lf 16443154597)) (lf 14564368537) (lf 3211535)) (node (node (lf 1728659) (lf 9150666019036560490540) (lf 1728659) (lf 1728659)) (node (lf 12685107373) (lf 1157560357452955718) (lf 12685107373) (lf 12685107373)) (lf 16443613413) (lf 3277139)) (node (node (lf 105014032031887) (lf 9371864833728054919240) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 1125991175703969830) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 1144021519950659638)) (node (node (lf 130303739125925) (lf 137449759113338) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448785) (lf 1108000968060878930) (lf 5436448785) (lf 5436448785)) (lf 68727731871803) (lf 8043618169236979400728))) (node (node (node (lf 112710479093899) (lf 7600896314765679738910) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322647) (lf 17248583844) (lf 135802505322647) (lf 135802505322647)) (lf 104576584825608357357895706) (lf 3326235)) (node (node (lf 819742003801809042) (lf 9371873826633658515502) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325103) (lf 141303619682414) (lf 12819325103) (lf 12819325103)) (lf 16711753897) (lf 3342703)) (node (node (lf 125905692598437) (lf 9372081008709192351820) (lf 125905692598437) (lf 125905692598437)) (node (lf 50033081294923) (lf 909817294749253654) (lf 50033081294923) (lf 50033081294923)) (lf 1990867) (lf 6641530507245635469328)) (node (node (lf 61026049810447) (lf 141301338177618) (lf 61026049810447) (lf 61026049810447)) (node (lf 185823237144659) (lf 891803993067012134) (lf 185823237144659) (lf 185823237144659)) (lf 2072701) (lf 7526983236581629083676))) (node (node (node (lf 1216014783430656015) (lf 9371873817837565493278) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622837) (lf 1157536166049300518) (lf 16711622837) (lf 16711622837)) (lf 6376087631) (lf 3391789)) (node (node (lf 1270064576834273307) (lf 9298276004821570879540) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 96718788214909369626001440) (lf 891797397742075930) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 3244411)) (node (node (lf 92919941079177) (lf 9372081014206750490710) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 7748380193164053757978) (lf 1679437) (lf 1679437)) (lf 9298276040563618382004) (lf 8043555114444149587984)) (node (node (lf 7583703085) (lf 88520216395790) (lf 7583703085) (lf 7583703085)) (node (lf 134154714497220) (lf 108864805388358) (lf 134154714497220) (lf 134154714497220)) (lf 2089087) (lf 7600842270470639566876))) (node (node (node (lf 10035389090458612408334) (lf 8855220876281263800364) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16845889723) (lf 1157560355573907498) (lf 16845889723) (lf 16845889723)) (lf 2105561) (lf 3211591)) (node (node (lf 4093878299) (lf 8043681238323460374586) (lf 4093878299) (lf 4093878299)) (node (lf 1614019) (lf 135253084668022) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 963877532842246168)) (node (node (lf 163831125229611) (lf 88520216608782) (lf 163831125229611) (lf 163831125229611)) (node (lf 61028197556295) (lf 1125991177314582566) (lf 61028197556295) (lf 61028197556295)) (lf 1144050661371822294) (lf 8043735258429244735504)) (node (node (lf 16308953269) (lf 1157540563022135318) (lf 16308953269) (lf 16308953269)) (lf 1108004270019068054) (lf 1056893) (lf 9297996768450533867548)))) (node (node (node (node (lf 11476770955) (lf 6862972508620426952734) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1157540563290570778) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3457297)) (node (node (lf 5704687641) (lf 8043591159733843034158) (lf 5704687641) (lf 5704687641)) (node (lf 16980091061) (lf 1126010968322555978) (lf 16980091061) (lf 16980091061)) (lf 16443547813) (lf 3539291)) (node (node (lf 855771900802187406) (lf 9150512914241415659596) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 119310502125765) (lf 747687707626749966) (lf 119310502125765) (lf 119310502125765)) (lf 13577380161132323012656) (lf 963883583041880142)) (node (node (lf 130304007577765) (lf 88521021947930) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448525) (lf 882798996593393702) (lf 14027448525) (lf 14027448525)) (lf 140204713140467) (lf 9371927857734559154200))) (node (node (node (lf 112711552868493) (lf 8855274911780210950174) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 141303083204716) (lf 8120639543) (lf 8120639543)) (lf 120410617757850) (lf 3490077)) (node (node (lf 5972893719) (lf 9371927869829187059758) (lf 5972893719) (lf 5972893719)) (node (lf 17114325175) (lf 141304022384750) (lf 17114325175) (lf 17114325175)) (lf 136354744303784) (lf 3482023)) (node (node (lf 125356406538405) (lf 9372026966613175435342) (lf 125356406538405) (lf 125356406538405)) (node (lf 120410416455883) (lf 7748380190965030502422) (lf 120410416455883) (lf 120410416455883)) (lf 66528305913909) (lf 7600761199080276983824)) (node (node (lf 96218744414351) (lf 141303754096758) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 7748542329347709157414) (lf 118211795902611) (lf 118211795902611)) (lf 68727329366077) (lf 8043492070646436053020))) (node (node (node (lf 113810124972175) (lf 9150566932148176764958) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 141298385141798) (lf 1531963) (lf 1531963)) (lf 6376054815) (lf 3391797)) (node (node (lf 120407060603027) (lf 9371846809433940754486) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105535) (lf 108862658117702) (lf 2105535) (lf 2105535)) (lf 1639378441399271468) (lf 3391869)) (node (node (lf 12416524455) (lf 9298276037806919712880) (lf 12416524455) (lf 12416524455)) (node (lf 1495254456089575501) (lf 7453376403172240179226) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 8523817079) (lf 8043591143241168617488)) (node (node (lf 11879702701) (lf 1157509776696098838) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 9224281872839343685702) (lf 65426781003847) (lf 65426781003847)) (lf 69827243663455) (lf 8043591149838238384156))) (node (node (node (lf 114908697059465) (lf 8043618180232095678508) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001260044443) (lf 13154656366) (lf 138001260044443) (lf 138001260044443)) (lf 140751985574048) (lf 3539273)) (node (node (lf 846764701413228684) (lf 8043708259921224646714) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 117111747322053) (lf 1098987169857306694) (lf 117111747322053) (lf 117111747322053)) (lf 8855504637150434525356) (lf 981891931620196380)) (node (node (lf 102816082649227) (lf 11007172744) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300615) (lf 115461875597394) (lf 114912858300615) (lf 114912858300615)) (lf 1144050111280234678) (lf 9150666003643397701648)) (node (node (lf 16308986039) (lf 141297311399958) (lf 16308986039) (lf 16308986039)) (lf 5973401625) (lf 2105597) (lf 8043708243428550230044))))))
set_option maxRecDepth 524288 in
private def p21117 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcbc63c88e30d7618343648c7d151e239429d84010b0d2a3e2fe860111e619644c58c7d06520cbc30188ef18f2238c35d860d0c8e2a3c63d84090f2a003c43784ad02a131f6123824910de003c3ca4c7b8cb2262c194832f0bfa180c4778c7911c61aec30686c90c0223cc2f984770b0e14e41ec48e38cb217f430188ef0be611ec290839507220e7447088e30ec20dcc03e838c98f3076c0ee886f001a1d8263bc6590bfa180c47785ff11ea0bfc47084d5065e262a63ac0cd0cb217f430088f30c0623bc2ff88f50be611ec23b82f305ce0f6407e85390fca161c63586c909ae1354306887d11c218741b9803f0ec231be0ee868f873a01ea32cc48f0cb217f430088f30c0617fc23b84fb0d1e31bc200840511ca237c17f83d298e707741ce852098e30a342e44c6f8d1e180c2ff865909f613f42fe82f305ce31b463787e500820402637c4d30bfa1804479860311de17fc47a85f308ee0bcc17684530526172463586df05a6091c124860b10de1e5435c80cb0a42003c1cc88de98db17f430088f30bfe23d423b85390a760f544724c6b8526114c2c385c90d8e1b8637086de98b711ec17982f1007e022a522c6010c0612ea347c6590bfa1c5c29b848c8cb3316c32c84810c02121c2ff84c9098a29142a985390bfa134c301847718d60f4c1b585030d1e2382635c5fd0e2e0b9c16f80970416318619f828098b712042648c5b0cb317f430088f30bfe23d463586590a7214ec63088e5098e120430186010bfe11ec25d84b9026a30dc281465998da134c2fe860311de17fc47a85f3034a21f40eb8291031e195c32c860b0c1e1ae437285c908d61482636cc6b098e121c24084d30bfa180430188ef0bfe23d42f9847b05e60b9c08087e508a60a4c2e486df0c161ae44de855318ce30dc28188e1026a0e5443781db0a4131ae24384810bfa180447985ff11ea23342aa853d18c226f2634c1350975319e3008603097131960698c638b2e28ba630c48109a617f430088f30c0623bc2ff88f50be611dc52281a510fa140c0eb8291031e0dac32c83d90c1e2394372853b089a1722522c5fd0c0223cc2ff88f505da0b9c10e88cd0a7a291262fc09305011a3e2fe860311de0e542ff88f50e2e0bcc173868f0fca00d407e8c5d8126001a347c4510be60a4c2e486e50c1e1a3c1af4c5b8bfa180447985ff11ea180c23d82f105ce069c27e8503090e131c25c836f05fe154c472853b1379316617982e70201315e29a827d0126082a62ac49f10f314ac43c4c5384fa03b2628cbf10d29313e1f686b0989b0254625c023000d312630185ff099213ea5ccc1e7026a2e623e8cc4905120a143e84c498f9a0a443fb4c4785be047a622c12f01f9310e07080dd000d310624a813c987711cc61d86a6987f11cc2f286310d4530f609780df01f930ee30686c90b0930e624a813e867f007400340f388260f52078c0f3000203c218fc2f707420c7c23f833f08260c224d7c9ad135e0bd261bc2ff06dd30d633582d6863f0e8418f847e98670bdc1834c318a4a15e218fc31f071130be00e8042985b14b42bb4c2b8c261aba375c60d0d911b56239863b0dc21a92355c6110d5611ca348c29108a2136c0c7835f0cb61ab434846318dda1baa312c6310daa18925ccc14d02d92e4e5cc842f172530a600f8006984f28dc51a82f4984b124c1834c2384ee08ac610c535041513fe26284fe934b26944d182f4983f079c14d8135034d3076262848f0919306e24d84a106d9031609880c49493292452582f498330d042464c1785f2001a328c6330d66194260ac3570671304e19c8bf997f205d2064c1310191185e30b86d50d051a163428694982303642cd8635181f1a8436c4c0d899a1232605c4cf09191afe26686be8cc71bb433146bf84f606222f4c5f50bd119be16b86bd0d7e19ba36bc6e10d711b1634a86c50dad302600f81950085301e24f848c8da714c424646b185f20c52302c6d30d61137630286b109b9301630185ff0bfa250c285893c9807025c0498440980306cc0bb46098c1219525f9c33d17f205da4f9c6d50c2d1a1636286848b5317fc2fe85a917e627cc2d54bf397e6129c5404bff8a6a12325f9c5a917e610fc24982fb13e612325fec2fb06ca0c2234cc6a10d311a5e359869693e714b44f94bfb864212e25f9c53317e521e630085ff042e1552303c6030bfe21e43034bf98ca62fde35086888b5317fc2fe8487099616a42d7843f17e7129c25689f315262fa630085fd07d615da535c01b00fa01b245dc2ff06d921e630185ff09b2136c461460790f2135443b45a9899a132c24386010bfa16a4303857913e5227e04780068c9f006c003460784be121c24081f31176181c2538a248c0f17f4300814305da0b7c05182390aee0f6c2ff855505e207145f98bef07d6181c0bb8a7514d629b4217889e8c0f193c3038695094e2fa45f683ba97e72fcc5f781b50c02180c5fac4b906422a025f9c4a714e519de36a86769177120424385ff0c0207cc2aa88bb17dd2fc6362864e97db289454e842f154922ee45d89f38956129c55d49df89b2136c4ac489f8c0217fc44f48bb82860b7c17881c50c0217fc2fe8577046a0fac50189df13e62fb44fb842f113f22ec45e853d113d2fbe25684a715252fb64ff81b513d12fae0da817697d32a9411984a714b1) (ReplayFast.packedGroup 6 0x222e013800690fb14f463842438486161a437c47300ee183c354461f88e618a436586a68c1f183c30f484f8dda1902335c6010bfa19aa3cdc01d188d1c7638e85028cd70fc42bb45038c0617fc2fe85030cd6258a3b8c6030bfe17f44b185030e3b1b3400346d7893e04fa2b1c56312a519ee30085ff0bfa25942b189568cd7136444e46578bfe17f4301896305e20b9c0d6889d09b226e2309c6030bfe0bc41738501092e31240d345038c0617f428145578c061804260450389aa136c44c41398c06180423d8477066612e2007c6130922180c30084bb001e140c2fe8603126217fc49b855709ae222c366871d000e184c24882e705e206a409c860108f611dc17982ed0a56024c04b85550aa603f40fa83d3008a0c14197808902da06fc5cc46138c26003c28185fd0c0624c42ff89370aae135c44586cd0e3a11dc17682e7043a10041ea88d10f36027c4924613801e140c2fe8603126217fc49b855709ae222c366871d0ec1155e281800f147d0a461978304841b180c3008161097504e62fe85030c0624c42ff893705ce0bc400781ad1116135c4dc40db8c26188a007c00f1882036c00786010c0604e206dcc39001f17f430085ff126e180c49885f3001e245c1cc80db111604dc25c41d78c0217fc23b85550aae14a41e940db83ae135c148818f0a421b5c32b400f8bfa17fc49b8603126208340068771025607741ce807b0c36182c32b800f11a204d444584d70522063a007c5fd041a003c3cd800d0ee2180449a85ff126e14f406d420d8cf617f438e8601126a17fc49b847705e60b9c10685390a7a14ec4688925026a19ac07e83d50ffb00743b0c097000d19ae23d82f305e2012c024801b0111083633d85fd08f611dc17982f105da08343b88089003619ac3fe8049026a234404d87608cd719ec28185fd0bfe24dc30189310076222c26b898a841b19ec17982e700e6083409a804b008e197e00e80fc841b17f423b82f305da23443b080db8c0217f449a82430bfe24dc146867b05e60b9c04d87fd01fa007406d860b0cbe083206dc6010bfa24d412185ff126e0a34301893103ba04ac38e85f30cd60b5c621800711fa036c154884e8cf717f424a86010c060bcc17381010ffa19ec25d476181961e6a33dc5fd0ec2234428185ff126e180c498847b05e60bc409a816b1116022c33d4795892a180c300815909751d8662a85fd0bfe24dc30089350a7a125430186010976056453084a7156d1c5e60f84ba8a071d8428185ff0c0614043008717026a04e609c84ba8ec3140c2ff86030a0217f43008935126e234427d853d0e2e065c24d813f02b22adc53a85fd05e20b7c0e28a61036a22b238bc5ff0c061c5c28044fb8c0618042ff84970aaa121c27d45038c0217f449a85ff126e1d8429e850311a11d862ff86030a02066c26985fd126217cc23d82f105be123c27d84c5098e1d843fe803b0ee204ac0ee839d0a421b04308862100ee01340e4838b115a014c49147618bfa17fc49b85f305ce0b7c09384530526172437386110c7e03ec0668281088623f4069892c8d7b183c35e45038bfe0bb43018501034a0b9c29c821c8a03140c24085008e2f0bc417381a7091e3122366c2f105ce06b400f81a88cf703d40c584d7009626e22adc6030c0212ec00784b88aaf156c2418556898714c42bc43fd8062001a020c6030c0217fc2fe85f311ea23bc47983fd11be0e64202804110fa075c26b85210d76183433c831a808317f43b0860111e60ff42ff88f505da0b9c020853d119a08743018601027204d4261464b8c26192a020c5fd0c0223cc02087950492180c47783fd11be10141cc85f30b0e1966366860f0cf60c6a020c5fd0c0623bc2ff88f50ec219644728ab109aa238443780410e2e11dc17982ed07aa031c0488007007226f2472c86f0ec201041fe86590bfa180447985ff11ea1c5c23b82f105da0b9c29e88cd07b231b410e80970a6e1284200820b060a00e40bd81aa90df1d8402085fd0c0623bc30088f30cb217fc47a847705e60bb4173887d09ae2ac429e88cd07b2087406584930fcb05ac09e47618c0618041fe8a8e880311dc17982ed113e031a020c5fd07fa1c5c61285ff0bfa23d430088f311ca14ec30188ef07fa196423d82ed05ce264c470837318b62ac426b887d007e01043b087e50802091c12188e710dd316e3018601151f124425c499389aa29f2473c8cd11c704d410e4831811a001a31dc021000d10062ff85fd11ea0a4c229860311de0e740ee812b0c0223cc2f982f30a7610042c386c70d92182c306863b0c3a1a9c07d807708e60334085804d188e20c2347c02b000d0ff632c85fd0c0223cc30188ef0bfe23d438b847b08ee238c26b84d510fa2384547899318ee0db41b98021007e01043b087e50256077422982930d1e186c305863b01f631d41e983fd11ce0efc0034a8f8bfa1804479847705e60bb41248c7d01961e524c9c5fd0c0223cc47284010bfe23d429d860311de238c26a88e109ae21f432c85f305e20b9c2c386c90c1a18745478c5b13261d8424881dd0ab61a3c63ccc6903592a3e2fe860111e6239420085ff11ea14ec2f985870d92183430e860311de238c26a88e109ae21f432c847b18f21a3c19783728d1f00fc3b0812b0d1d238e32c85fd0c0223cc30188ef0bfe23d42f9898b0652)) (q (ReplayFast.packedGroup 6 0x13f62ff85fd0a4e13342d644fb826e018c23d84430882133c294818709f613f424e86c689fb04dc22184cf088214a417c848c89f70be4603861286930dc41a3c1ab0d1904de09b82e700c60be42ff85fd08f60bc462a852b034e0d1c2d684cb098a1b7a1a3cc03000d04de17382f301fe018c17c85fd026e26841a3890f0ff203443cd8844868f0b9c17980ff00c60be42fe834710161e6c0eb43478bfe17f4069880f0b2e270a09bc5ff0bfa149c2d7406385e20b9c09b80250aae018a183c0d5145d018e09b8027004a0b9c179830701fe14e417c86030c0217fc2fe847b05be0d1c24084870aa60d2428084c506de30dc221828111be0c4402e806300ca13ec30584fd136a26ac4d089b702e210bc48744fd8bfe17f444e881d112a158c4414349804e11ec36f4347804e11ec36f83438c0617fc27e4137860e180c2ff82f105be04dc38b802d0d1a0d1c1a1834903921f4c4dc84fd892e13f23e9c2e705e603fc03a85ff0bfa1f6c40784d70fa51f6e1798c4708f60bc404380750bfe17f43ed84d70f0a232c4a1805313351f6e03a85fd111e21ec40e88950a1a0344512471788f600bc35c86df86e2140c00746b98c0617fc24b84c909f9182e03a85ff0bfa17cc407874b0fa61f441ce81dd09ae1c5c36f860b0d72148238bc5ff0bfa203c2f985c90b8611242c88443101519be3378520826f11ec17882e70e2e00b41c58c55035a125c09b41d781a6033c431413785f2180c30084bb06220c8423d836f0c2604dc09a81d68c270bc41738613035913ee2fe84fb0fb5203613381748e2f0bc4173855798aa069a27dc5ff0bfa232c45f8c65114d0c1e30186010bfe155c0148307137213ec24b87170a010c1e015847b00460c1c61b82f908f60e2c188430788f60dc424b836f05f20c8418347a38646004a3b8c05113a91c9e0d384fc8d8f125c1b9468d8c0617fc320c00f0a02140a110c2e705be133c265828080eb088403a82f105da0b9c16f89a48a07140c4dc42218442190211fc02d000d0886110832f047d190603a861585e20bb417382df135d183625083068aaf134c23d82f105ce00a401581ab06e2140c007428d804620c211fc22102d6155a110c97500eb17f430182210f4608fc46a860d00ea17f430188c510d208843d181290e4e0bcc17380fd019a0074621828d000e244c36e80df055218544ad864108b6043a146c5ff0bfa180c4b1860112c208fc46a853d051a1c9c2f9801d1886001c48980df12b611242cb85c480eb180c2fe82210f46231443480a712a6028c11f88d500ea1c9c23b82f305ce0d7c1fb8097000e0074468456381a2318a1afc6010bfa08cc261423f80ea0bb41738795043a01d43ca85fd0c02180c4b082210f46092420485ff0be614e429584910b0e154c10684b90d8e182c34687710642237c17f823f011e07d4473804111c2158a11fc5ff0bfa180c4b1800f08a21c9c23d82f305e20b9c003864f003e0074044823f01fa012c1af84d303511dc603a87950bfa1804301896104421e8c12484090bfe258c39385f308f611dc17982e707a6025c003801d004203f44068c6b09a61dc41b6800e91c318042fe8c308ac717f4300860312c211dc50283f70ac5237e30085ff079e14a42a9433f811a0cfa336c2d7018219b4314c6cb0c51231632f85fd0c061c9c3cdc00705e60b7c047809302391e0633682d68cbf0bcc00d879a80eb180c2fe872700ea227c30185ff0bfa0bcc17882df003e006c00e88e50386311c4628869009e1e040198031001e14042818a6f0cbe296a03ac5fd0c0608843d1807511c22394393800705e60b9c46f88e78c0617f417982df03ea024c020811d014a21a2472c5ff0bfa180c4b182e705be007c00d801d0042273c2d482810886276c489859712b5238603a85fd0c0608843d1872705e60b7c026812110d20294081804111c2001c00f801d1422197c50648e18c0617f417982e703ea237e04988d511a303f4306c09b101901d617882df00ea18340e548cd892612e2306c60d044225ec03e88ad8652004a03ac9e50bfa180c46289ff0372271c03a897a8cbf180c2fe82f105be01340d981c3118918364f284ad13dd01d602685fd0c02180c4b082210f460924204812900fa03043c0862903a2183430e807488bf18a4365861c8727125425c423f8bfa180c23d82f105e602243c0847707260e6c1cb893f1232003c1c483650665088644c808f1132028c30185fd0e4e0bcc17882ed05ce0b7c003801f00360074010865f188e203443488ad04420104058895308be08fc068895b088616a411881c3139e29244628611836e297a11fc5ff0bfa180c4b1829308a6049c2f982e705be03ec31c863f0c2a184432086e7021e171415485910502244a110c5ff0bfa180c4b1829308a6049c2f982af044203ec31c863f0c2a184432086e7021e171422d85910886256a110c2af0bfa18043018961047e17fc4b1829308a617cc068895b088616442d485c504421b74330c6ed0cc122b62fe860305e6311c43485ff12c61c9c300896108ee14e429d853d128e23541ea8537115a02f41e2823103e6110c48985a9019e2832456c5fd0c060bcc623886908f60ef41f6895b0712034449f89cb14360de450b465f85e60b9c32f489985e60bb423b80c68dab049c068845b0daa03ea0e9c1d30a41) (q (ReplayFast.packedGroup 6 0xe8423f40638822031a004c5fd0bfe1ca400480df004a03f406580630bfe17f4179847705ce0f6408040df81be17fc2fe80090036054407f40df88f6032c06f836f0012009c2ff85fd18b203fe40780cb00c617fc2fe872908ee0f644a4809d01fb10043d340df85e20b9c1a385ff01be180c17882e70a02069c24d816b1489037e17882e701be1a340d585fd0bfe11ec17882f301161e140958009009a01d42f984d318e61b04356862100ed037e23d82f105e6022c06580090bfe180c17382df06de0dcc01384c701be0e1403681c5091e1e5439340df88f6032c300860308ee0ccc07e849b0971032e004804d0bfe17f403a86030c0217cc179847b05e20b9c065801b0046009401380ff101e049c06f808b0f0a07741ce811f09a631cc36086ad0c4201e208fc47b05e20b9c1a440df89260cbc25c40cb8bfe17f439480070bfe17f4179847705da0b9c06f832f01961e9c08f81019292027440781510201047e0318477012e0f5206fc49318cd002e301860106422332004c00b0012037c194832100c617fc2fe82f308ee0bb4173821d01960f6446c87a7013e252206fc0750bfe17f448d83990c022594202800906160c6433e86ad0d9e002c03186030be60bb417384b90926087427e824311b101ce1238152801700242ff85fd0c02180c179847b05e2002c3c2808906520e4a005c00900160ca4005807302d60052005c00b12e900d62978be8801717fc2fe800b12360bcc176847701961e9c004806302a2203c04e894906420f62005c5fd0bfe0bcc176847701961e9c300896501be01d2004c5ff0bfa0bcc23d847705e20bb400480890f0a00d406587a700161e5418a40fd88f617fc2fe8139091e0dcc32b8936807b0d9401bc021008900d600485fd0bfe11ec17882f301121e1401a880f006e11dc03a860112ca0bb406587a701be246c2498603007a12ea06fc409073a0774095807b0636188c33a867e806f17f42ff82f305da11dc06587a700c60e4201ac5ff0bfa1ca401b80df10da00d400340df8bfe17f439482f305be048419f811e806f002403185ff0bfa1ca4179847705ce03f419f809501be0f541fa895d131225241da8956806b17f42ff847b05e20bcc00480890f0a01d43018021006a00dc1c4889d0a0224dc4a184d90ee105462ff85fd0e520bcc17380fd003a317201ec0630bfe17f417682e7101e027404d894911b20bfc10e81350095002e03185ff0bfa0bcc17682e702020874407809b11b1002600481db065e0e542fe85ff00161e14095803d0d5a188403d403d8bfa17fc00587850012076c30089650c920c540a1816110e6091c0a8400b80120cbc2ff85fd05e611ec178808700161e9c01e83bd1292140c44e803b013a203a281c5fd0bfe24dc03a8603031613642808a7c877b018c23b83d8807b17fc2fe806308ee00f41de439580c617fc2fe807505e611ec23b82f1073a0e543c28937010e002c01e87a7077b203c1c8c09d0721076e03a85ff0bfa076c0ee8873001a1e12004c5fd0bfe0ef43d386010c0613040b080090f0a0c5623d82f105be0c521dec3bd014617fc2fe860112ca246c2028075073204a412480c10c5e19d433f831a89fb018c2ff85fd0c02259423b82ed05ce08741ec88d90a7e25221dec6030c0213040b585fd0bfe22643d382df05e60484436891b13c617fc2fe860112ca101403a83990be611dc12480a712ae0fe42ae86590b090e461ec8948862b0e340e585ff0bfa250c03a88cb0a1a17fc2fe89431196014c4ec41d38d8202a6356862080ef07741ce807680c7018c24885ff0bfa02a42ad87a6815314e42ff85fd0c02259403a85f30252092420485870d921b2c30e80a918de1e12054c60100c6316c2488603001a12ea031c5ff0bfa18044b282f305da11dc06587a70812092429c85f30b0e1b3c356862d0252018c05180c080c7316c2ff85fd0c02259429c82f305da11dc06587a7049217cc20485870d921b2c353812909221ca403a82e70152018c19081d3061e250c1c8852b0aa60f4c1de83bf12ba001c22b801d08e603f4225880e83a702a462d832100c617f42ff847709221ca4300847b0d6214ac2a983d3012e001c010801b071502a662d85ff0bfa18044b2853905e60bb423b80cb0f4e09242f984090b0e1b2436586bb09221ca403a860308f60b7c199831507ea21e429585550aa60bfc49b839509fa02a447a823903ea12ec0a388cb03a6134c38e44fd8c0217f42bb44fb8a4a02e6248848c81670fb405c406385f2018c62e80b286870be41918304862b127446f40a98bfe17f433d80a912ad06b6356863e83130c8c00b40a98152281209bc52b091902ce17c82e705be02cc0d682810a56180c2ff8137031219020d6c2f908f6149c0d683150686132c2628370868711ec1a1848d093a0dca18ac0b30a4e0be418a84c50aad0c5617c82f105ce04dc0d541ad8d1a3154309418988f604dc35c837106e6133c0bec49d091904de0d6817d091902ce17382f301fe018c2fe813709fa13ec2818487031202cc4d081d783ae202c3fc80d50f8d02ce17c82f305be04746238067062a02cc00341d783ae2114068890e8a0704dc23d85630992133c1b8800f0a0604dc2b184c90c0217fc240855505ce180c1788c788ac704dc03182f9030e155e24681ad85e20b9c24f84970359) (ReplayFast.packedGroup 6 0xf0a45bc1e301151b2e251815e8d7317143708c34877f05640a5415f82be1b2c2698335095212ac45b83bf092a2a045d581590d710efe24a82fd0b621b54190860d060a0efc1cf837111ab19541c548d1892a1232407c43b012a203a3fec2fd0ff921d617e8c4c8ddb047403846cb82be1bb43658874919b0a6c0ef82f48d972a94551816f09522f845ec887902b2052c15d84950d9604f40ef81c8918b287c50e82f48ddb12ac0af86ed118a05645d548c58dda125452286b9827a04fc14d8a7f175621e40a581df0d711bb637684a9116f12545488a93176e056443c813d027e052c0ef829b0d73092c35c46b38a6a084c35948b3882e031a450c1eb0a451bae375858490e716fc224862c8d9716c436a832107061b2a376c2f90daa21cc19083db0d0e1bb4306489d842e081a10cc2190dad226624a816b065212f243cc15902911dd61cf838a8e4f1c9c3454327812e082a0afc4a30eea21e42ae84a91712025c5218a4102be2e02180c3ed189e0c4c1d0832682bf124c36a832107ce0c4418083cf08fe0e8c25e84b902be163a180c899073e0c02193c313064e11fa44cc53307820f9c23f42998b6a16ac14c85d4910b09442c74883812e08223bac775172921ce249832110e60c4243ec323062521e62558b7090ef124c190830490af127442b46df89561b7a43ac4ab178921ce1ba8c150609215e1e78308901f14cc1e247f982be05223bac4a31702128c3ba47db8752148a3e9c3a30a451e9e19e879b8d0a0ee23bac55d0eea0ecc190800b0daa1a8c5208b4d161a0cfc365847507ed1dd62548b8882bb05740a4477181de04bc23f475b8a4e02e2350c42f0d411ca619786408e4f18240b9471d864630ca38bc31d062116c619083108b5f16c424385ae8ddb0f1c34b83b68dbf12a42518bb68c87190c16b46db8a6a1b1a36ac32106251b2e320840b08fd1b26207858e8d8f0bdc249848c8d7701f400a46b985760bd208ac11500d11ace13882088d5f12840a046ad87560222354c59f09191a9e1ed86a586ea1ac2351c42f06220c4c1ba83db0d430cf434286788d3b10bc33c868506751a36118814c82fb0bdc293817c8d13085c33e467f89420c2233ec53504fa024c104433f85f20cfa33dc535011e082a33cc42f077519d635e866880ab05bc02a45e78bee31aa2f2c44b0da904062fb81008b0f17e443e45858bf2161a093c5f90b0903ee09380fa8b8717d42f245838bea179a290c5f90b0504ae2fb85c280f704ac03d41298bf61482060c129018117162fb85c48b9317dc2e445c18bee17022e3c5f70b8d14762fd851c8ccb19d4332465d8cea1972333c6ad0cf9190e35686428c6f199c31b46358d4218d2339c6cb0cf119c6376869c8c671acc31944738d5e11ca334c6a908e5197e35384728cb31a9423946578d4611ca16bc67105ad195617b864e821f04940874111824a044203cc12b00f1044e092811283b717fc0ed411f85fa047a07ec2f701f9037e17b80de80ef04ac03b46478bf631ca320c2f7184918fe1c88c04811704cc045408582660212044c13301110c1617b8304810f04cc043435185f60d42090c12d02410476096811c8a47180c291430385ee0c0a184c2f706110f0617e83c086030bdc180431385f20c4a188c2f906210f0e17e83c2878b0bf41e2435585f60d52063c131018d0d3e17d834e86a70bec1a945d58bfe17522f8c5fd0be1163e300858e823704b408d45ef8bfa17ba2f6c5fd0bd9174e2ff85d28ba317fc2e845ad803e16b207fc2f701fd018e09880628c5f1b2c323462d85ae11cc61586728c4719a416b462185ae19d43394613822a01aa0e6c01b00fa011a0e3c1c705b60732308c1470975182e30586110f2a28e2308c60b1526129c529460b8c161e542528a428c172fbc305453f899a14fa305c4a514bd16762ce8c0f0d1116b6264819b030d158e0df814c8ab700a462e453f8bfe17f429a853e8aaf180c2ff85539162135c45a45418a8206cc0dc8a728a831844525453f84f616b228fca9307be2a921cac443012a10f2020c39506e617fc02083950b2a23a2281c6030bfe01d44ac8595121113f630185ff00ea164c49e43998bfe17f41cc8373120e164c48243998bfe17f41cc8902880b10142818a96880b13f4202450d928222cc285893a8a072a341f189ee89fb0f7c1f289f6880b2aac1f08a04877b167436283ba876b023408a80bc874f19542ce86670db50e664a5859512990e562ff804111b6164c46e43738b32165c004430790ee142443a42f38bfa223c301888d10ea142c4dd405585e2013416f81c9066a0b9c1408443060e015445088ff036e0dca02ac33508860bcc0268c4706f60dcc41e805511450c1e19a844305e6013462385ff0bfa0d240db837b068e22dc45a88af0b2a0c1a1c9c87f0b2a224a1c8c5130a1a01d21b9ca2508662afa1a4ca2504ce2afa029c0530e9e01543ad405380a2014c41143478c0617f442b88530a16208218ac92b1252135c4434291801e180c2ff891d0a12221426b89208063197c30185ff1162214c49e804f0eea00cc018891d09b62232123c5410a9a1232121c3a708fd07a62fd851e83b715442e841518bfe095c2a4858e827307a40d5411f8a62025c1e241018526171a07fc4930521018e058824f00c503f624c830481bf126418440cb881a)))) (q (q (ReplayFast.packedGroup 6 0x1e428184d5118e01843c145038c061804432805f0efd130e4b781fd12d90e5655283e3157507f630085fd18590376305847b041a23f406e415f8c0217fc2fe847702be0e5421f83f70b5e07f42bc439580021b320afc4770a6624b2074c93308ee03a2090c0890146182c17c893308f611dc17882df07161ac428681c901d30d1c4968c0c81cf0b7c090811d01ce195206ec08911ce180c300800f125e037448f85090c1624cc0af8343131d03763008089014611dc176860b1266057c1a180c90f320c144738603125e222417882e7041a03a429f81ab05be03741878927014e2134073811c862b1424285872682bf02243018601125e239c0078505150103a604488e711260834301860108f623d41b6800f125e141455f40dd88f62352044c0551326025c0498088815724cc30186010c2201c2044c0a3120a26bc06e805502be03a4044860b041a17fc2fe847b08ee10fc2d781fd09860fdc10f88150d6202ac0a6806111fa0112044c89314f2264c48d839501e228bc04b8893155a264c1ca86010bfa158404483db0aee08042be4089918610bc47388930c1624cc23d82f107761a8434e869506ea0d5c49b8bf1008a0c54044850302e515864498aad1186182c23b83f7158a1ac42b083750d410d1e4998533181903a630582f9126603a449a852d181903a648288930a7e03a20afc60b05f224cc106847b08ee0dc41a3815f181a149c29983d50c29205630580a308ee0fdc3588375118616a45068a59131229923b0c7fb1092033c47c434782be01544c986cd01260bc4173820d035611ec1b888e7118618042ff85fd087e16bc44381fd0a6a15e41a3461586121852366c60b05f21d8202ac0550d990bce178847b05be0e2c0e4899b11ce230c4a182f28d9b083423d83710c1624cc30a834312e90d1e10f842f1341087e46188e715561b2c536415f9126270a070c7ab1032034c40a4055803e006c00e88c311ce182c02a80ab01c2057a055c0550b52182c23d838b0d620f6c05188c30c0217fc2fe8477076610fc1fb85af0a5a15e412f821f06be28344e7842f0155015623d838b1126015446140e1803a16a400d82f105be007c0e4847b071600744d7890511ce230c10680e103161b34287834701c6040c0188a110a1622aa071c795139d038617882df039211ec1c588e70c16083418380e111fa181a070c2f105be072423d838b1292239a06ec2e7126a037407080e31889181e1c8860710f503862ff85fd05ce16bc0708c4482bf25040af8a7290f7180c1c8887a8aaf0bc416f81c908f60e2c47388c313962844512837b036e155c18340dd926a182c17c85ff0bfa26e42d7800705ce037462249b98c160be41738c3d000d24d6305820d08f623f449a49b79126182c4998999926e266249ac8930c1624cc49a8998936b01440278726935f182c00580a305be047409080231126264c0738a88934b133413f818681d3157c56240e78bfe17f407480e70b5d06b637381ad01f5264e60b860a8c7b03ec03b860f0c7926261f186a0920b182c23d820d11ce003c47ec00b06d9239e106860b001629f2449c60b0016083453e890508f60834305800b06da24cc301860109720ca417882ed0976164446182df001e1764449816d150a185401a843d14f610b44438195038a262447348938c16002c47e400f8882003a443c6030bfe0c54443889309aa224218ac18b0c0617fc4ef83149313182c17c82e705be246c63048b184ce05da455c6030bfe22d439384d5116115060b788ab0a81230e4c487951475184e01186129173180c2ff80751186164c45c49899312295a4c5c90d019e20224c4c4a7153925ee622804a862b180c2ff831492cb08c405b4933892a124c17882ed05ce0b7c61348898c0217fc49984d71111258e21783b88c4b2fe419d45118012180c2ff85111169140e0d78070888301d426a80088157040c06c862501550ef62ec83bc819b05bc06685fd05ce0b7c2c8843104ce1104140890f0a0a140a4b0c4a31565256e54083651375255e2c9884492a700b40c3494d80420d941a848fb89b2135c47d494b8352010a4a4c5070aad251e23d820d11ea0db2179c20d05e20b9c0d582f30aae26ec0db89aa92870dec4dd4941957600d4552493f89b605ca261c6010bfa130a49dc195027915062a089d8926f0d5c49ac343151124c62ae85c2925b14b41fb492b87b60eea494c1570279083647a820c924b066c1b7492395060f2453d4921892e1232393c7270671247623b8097011e0fda48dc2e705be317a460c8c114e524663ca81c4841b2a042538a4f091e08344c24917894e29821d3c3a702ed244e264819b003e0612483c0970789241647a8a809207126c24648e78bfe140c28588e711451966370865891ff024c62541d38c8e074c03b48e78a16239a446c5051185143644686030c0217f428645118a12230a283c5110a0e01d247ec795146d23d6005860a91e7128c56048ef894e293a474c8a311cf165445e48e580162a12470c4a31555232655585d91559230653c85d914ed22ae0db81b5139d015653c805513b50c1e30185fd060d223e0ab8148911b0e4430186010bfa230428488c890f714244554307911a0c1c43d488d8722180c2fe888d0a16223a46fc4c706a123763608128810b021c04281ed002d2366299843b012a) (ReplayFast.packedGroup 6 0x237a073c41d018d038e3ad85d481bb0dac18240cd803e061415b81868013002446640cb80120c0205ac0090ee102ae004824280830024065403180120c7a017c00908fd003e00482f480170a740498c44801300bc00484cb05f624cc5ff4009801e14ac018800b0012010400780ab0a6223ca055c03100160024020820d001e16e42988960808308340208aae80eb06d4453400b801e14c403a8abb0abe01d4007800b0a562ada005c00b00ea2aec1068aaf0062003c30085ff0b7224540ff80b4801700c403a8abb0bb6177400588c10c0217fc2ca826104ce157c05580b58aca23c2055cabb01560ecc005800f005e18042ff82f105be07dc46b80b512aa147c1ca89ff04621ac40e283850a82231a05ac9690c0217fc2f9847705e20b7c1fb80b50162028c118886b0f4a071452f810f0482231c0d8864280eb00c42ec800b118202ac1d9802f05f6033403a8a2a8157003c29b80dd001e14c405540dd801e00c4106800901ba14942978aa70b722a8206ec0dd11c22a92020c5b9156d002e30589330c0618045fa80410c16002c4774041805e00b417d8041000d02ae4648aa480830d7c48e800f0406182c18980ab06be038c017802d008103264c58860808300241d9800f006200bc17d85ff0a56024c6018401040207ec07983990082159c515843101cd02ae1af80e30192003c01885b90a56023c6018203123a2b040558a0281cf2514469809f0f39039606887f681c703743ca8a3c81bb14dc00740c9805e00b417d820d000e032404b8aa08193003c018820d0a62023c6018203156624744fd80ab87c60e62007c02f05f624cc605800e8113229445385931145003e4738031001e02242dc8ab718aa290a044c00f14860224007802f006208342ff82f105ce02ac06481ab0042037448d8097012624345528431144903763ca8a5f095a305c54940c9805e256c4dd802f05f60b9c010804918ba3112055c00f005e24cc17d848d18aa0224018841f18060d341a2859b0db21a64055822101ca10e4064804913750326552802f1266083417882e703560ee41e38bfd124502ae49986030c0217fc488820911f631a44404089801e29cc01782fb069201d6049868e80ab31a40d4400f805e0bec499848d0062022405585b90b2601d426b802f001e0d04064835f00a9032610682f105ce0b7c0e283070352315448b40ab8012180c2ff82f105be141c05581c5111902ae28380310012022420f802f0c0617fc23b82f105be02ac06e835f019222e44a881c907f20e1428784fc81bb141c018808906e6107c0648031005e0bec30185ff05e20b7c45c891103920a3411040ab8a0e00c40448373083e00bc30185ff05e20b7c1ed80c9117224440e48221015608c41da40ab87b617fc301891112360f142fe86010aee02ac35884048193141400440ab8bfa18041ed8577006200bc30185ff05e20b7c45c89110392246c1c283c50809022601782fb1266180c2ff82f105be123404480ab06be07140648c5501ba038c1a588bd0a162562071c63f0a21037601885b9122d0326055835f094e28ca055c031126600bc17d848d0112176452380310112176401786030bfe0bc416f8c55158216e40558959069618fc48c8510815700bc2ff82f105be142c2848795038a22d41a588bc811300bc10685fd05e20b9c16f80750012003c26b8341068a24e444a83910352246445f4055894a128c4728a96806b0d9407f402f805e24d2018c8f5151100be01a860b0112015417c8007005e14d4335801b1186239c4d586cb137d00be02a860b05f2001c0448947006a239c23d82f105be0e2c0e480ab0b5200bc018800f0a16142445484d50a2102ae305833f05e500be01a82f105be02240e48947041a0b9c2d480ab035200bc018c68d14bd00be01782df05e2072423d838b11ce003c287803101c502ae305803508f60e2c627843f0d620fc404488e7128e230c4438557085e087a044c8e7128e003c02a860b05f2180c2ff85fd08f60d1c0038025005210fc2d7817b02fe221c5f6838b0c0e0c1c14884db09b224f201ac0350c16002c4f64055811e00d446188e70a7e024c4f4815f03fa1b2c502403591ce224c30582f91186083430186010bfe17cc23b82f105da0b9c051808901ba11041ac835b006a0ac4055895512be03a426c889b035626bc435812500aa264c0af87fd07ee031c2ae8239017e0f72055c2b1006a239c06e80890146182c17c820d0c06180417882e709aa136c4a7889701d206a444c860b05f2028c1588601011200d430180dd11ce13544a780e905e20b9c10684db112e06ac499835708ee0bb416f80c9047226144c7830501ce048418788650036143405281c5015623b21eec461056630fa158c9b701b908e630186010bfe08e201ac0dd1126182c4998035133108e63d084d50f4900d601a83e30c1608e40058a7a8473239c06e860b07b61ac404482f9041a18042ff847b05e20b9c1a3838b0472135426c889b0356025c00d89928473239c06e8441006a159c2ae80890146083430186010bfe0bc417682e705be257c47684db0472225c3ca81a8806b0f6c449860b05620f74261803511c9130e55681fd15550ac644983db0986182c35888e701ba110422e88c306b60d6404486010bfe17cc23d86ab0cd21bbc30785c3059a0acc158838b009a)) (q (ReplayFast.packedGroup 6 0x163c29c854704d104d616e856d0be1049e096812f054a0aac41782a703ad01ce0968055019e04cc3a782870bfa048c09781351026076409381d70c7e21742fd839d05960a9441782a710be01ec30e862f00e50b2e12281d905ae02a403d41278bfa0914099812d019e1d3c0ec8287024611f417785f505560b5c054807b073a049a09ac12d00aa033c099874f0bfa07a4091812f05ca185409a82cb047a0924120882f10be20b4259885d073a0a9c0eb856f0aba15c442d845d0b861bbc35585ff0bc715242ea456f825a04bc06782a703ae04cc3a7839d050e11e40918151110a17fc43085af0a722b0c2e286e50dce1af435585e307690a9e16e856f0be104d602a80cf025a1c140978135054e0a941558823105e075c0a3866b05de0b74321466b85ca174c331c2230ba9190e2f885ef038a14b426685b2826b01540678133025a1d3c23e82ef026a0774093413580aa033c30a8133025a1d3c143812305ae02a431b8847026a12dc42f42698b8a218209ac055019e04b4134882d0bfa04cc3a781230c2a0a1c16b80a90c6e211c25a885d0c46198c31086e905ca04d42ea8551013a2162134c055013617f209ac055050e033c0f4812d025e0b9417785ff10c204042e2853d09ae20b40708135035205bc1344637873601ea30ac12d0bf617e442e84b310bd049e291885c80ab17f409782e5024e20242ea80550bdb15242a387df013e200202ac12f024e20242fe88070492102402a45bd8abe170a02ac12f100e17e417285d30baa149c29c812d0f7e0aa409987450dfe048c23e82ef0922161429186d1100a0774310828505061f3c3ef82230b6a133402a422385ba168427d85f0824f04b409787bf055204cc3a285fd08fa0a241118807049210242de86150b6e16bc20482490bee048c16e86210da2049c2ae85f08b7b04bc09681e905ba2ad431b85ed03ae04b409787bf08c217dc0998745024618fc40281dd073a188431686d10b7a161231fc47d05de148a31bc5f7025e04cc3a2812308fa157409386d10c4218560ea81dd0f9e2284402411f8a62025c1058575023d088e2db82230b5e185230bc54b100118560f48611932e04cc098860d096e0042306c1330262004a111c2dd0be20a242fb812d025e1efc15481330e8a17f4091847d05de15742b787e3014a08f4291880503ba188c330822283d30b742c885ef03d1182e099812d0e9a077441f4607825a04bc42080d10fe90396096812f01c9180e096812f02621e24068878e8c03201c067885e8bff033c22988608bfb04b409781310f22033c3c545e98bf209242048c3a83d30b942c885d3026604b4097847d03ae17cc2ee87690bfa07a40ea81dd0726228448441e9825e1fc417285910ba624342298293025a20f423082b302621e5c09987690bea048c0f486210de217a42ff89090abe242c25888f70736101c31645ff824618843618133076a1da20f4c12d107a1184098879702661da42fa8123048a0924438890b096624241ce84b703d223dc36084070d5517f6096812f03ae0b942c885d30be6177423e82ef0a4614144844113814a08f432181128be704b409785990b2a03222eec12d025e164c072c0e5108500b623e8025005a0e2a2edc2ef05ca04bc099894a8b970f243d3426f812609bc10445a9837e05222cdc3d1005d15f61b183528aef0c4c1d086b08acf149449045658a5a13142da435586a60e7c1aa4561898a149c2e585b2837707040dd800e8aaf0d941a7429989960a62150c2b502820a8436b45418796190229fc2f70c19148613b822f064d0ee61dc86c50b3508a611482110409147e1908493097914460498c528a1f04cc09684ad094a29741108a708a1b04cc09780448a0f0f8c1de4503842e1b5a27ec4d9152a12ac52844d9895a12a453144c3894e2a4223fc133025a01aa23dc133025a0e14035446f9452128c511445f88de117a23bc4ad130111be25684a514b9117e54884a714a110062008980888312944e940b3825a04c404880b2883b282c2568a14880b16242aa4401894e26321fcc5a70bdd0d2e1d2834a84a7094c125814a877706940a042e186520c4209dc2e905c2092c09f813b093606aa1dac1dd073a07a21ccc2490812030422f8078872b092429041a388620ee20d0c41308160c4a0cfc1a3033e003a0cec19d0342003a1c8c2bf0aea17c21b9c29f03b50d7e0ab849510f204fc494834d82960aec125800884a3128409f418582b209440a540cd832a06140c380cd06810d2e0f18061010d0d262d785b50a4e1752176c4cf05da0c4405586b08683065449d8301068205021a3c42d0f4d0d1632c85c4867f061c0c2813d02820cfc14a834486830a541a04345856e0d060f0800e867f0504129813c863f059c09e430782ce04fa180c1951276094c0a042f588160fe2179c6370d150bc60ab829b827a0a6c09f42ed805a0d42173c29502810ac621682b085bf05840a440ab881a02aa158c33d0d0a0eea150c24d052101661bd833d0c2e016214bc4cf12a50a460f38297001d0a360ac84be847304cc0988238848704b409889648473055c0084221837e01a210fc5370781083654584ad14a90806205802e83fb14d410441fb842e08120d8c535040d05fe00d807d039a01140afc2a1188904962b88884824311a4236846f0b2a0aac35c40e986c6) (q (ReplayFast.packedGroup 6 0x28645108133025e019407b8357008a267a07bc33909ba1a0205dc055025a04bc07882e508fa0bbc16e837501ee04d41a485231446132c266885d10d2144c50c8825066e072405d884a826b11f41778523025a0b94383866310cd03de1ba8055025a04bc078847d05de0b742db85af0a46288c2f8885d0a5a16cc2658a19066e0dec42589c901770dc400d847e80e704b4097847d05de01cc29187c080e704b409787bf0f6603c402a8a2108fa0b7451180730f8a165c26a84d7145a1edc3d585af0be214b42d984cb099a28641b88a0f007202ec1ba837b08fe272205dc133025a04bc23e87b90e4e0e2c03bc1af00d101ce096812f01e2015451186f905ca174c2ea82230a0a1f1a02ac0bb025e015403980d5026604b406987330c7e1f041ce81dd0bf61be4098878703d211e417582e508fa01dc2ea87c508920a2407b81d70b5e0aac55a8abd09aa14243db87b9026a100c1ff840708121eec3de87b50f860bfc2c784af0ad630641b64135825a04c4097878708f2048c32b862d0c6208f412485c30f621f0c2ae888481ef04bc02a807301aa04b406982e50baa1f1422480bb02661ccc31f87c1073a07742fd812301ee0486334860f00f503de097812d02621e1c1ff84090f7a04d43e14077817604bc02a807301aa04cc09680d30e6618fc3e0839d03ba17ec098878703d2048c29c80770f8a112414485c50dce1aac20183ff08121eec3de87c30a9604d43d781d70482048203bc539017604bc02a807301aa04cc09680d30e6618fc3e0839d0bf604c43c3812300ee15242a887c30f76092420484450dd6197a03bc2e50ba602ec097805500e60354099812d01a61ccc31f87c103ba17ec098878703d2048c17782dd0f5e0a0c12080f703ae0d2415584cd05ae188405486f10b06142c3d681c9009a01da07bc12f025a0b942e9852702661ccc1ce86f902621e1c09182dd0be216842ae848d048e15143dd87c3088a17a205dc05500e60354097812d01a61be4098878705ca0b7422a84590852109c22b87bd03ae1ee42f885ef0ae60a2c265848d0b6617542a6854f013f1eec04f87ae80e704cc096847d05de01cc3a680bb073a148c41f40bb88fa0bbc29180550c0602ec3038409024604b409780730f66112c15780f703ae116435586c102661d3441f8505076903de02a86030176181c096812f00e61ecc225812305ba03dc2f8855d0bd10b2e06d807a81ef015409680730c061154214842708ae20ec41b812d025e1ecc38082e505ba17c42f785730516132c2d9848d0baa153c07b428b88fa0e1c1f58a9884d313ec2ea85b281770abc096807300aa04bc134828b0176115422c883b026a075a157c12d00e61c040f4812f05ca17d42fb897103ae198c421428b825a01cc02a8603080e20cc258860b025a09a4099874d096e2044122807b0c3a18bc0a94269825a04cc3a6810d873a0e6c41f84b1106502ee02a812d025e01cc3d9844b02661d34091847301b602ec41f84b30962204441981d90c6d02ee096807302661d340ee80ba81ef026c41540bb825a04cc03d874c80e70154301812f05ca034403985d50176181c071c5470a921fb404f87dc817704bc02a80d10c7e116c09680bb03ae17d417280730baa14e42e983490996180c124840909021604099812f0e761fcc1ce812308fa12e42c286cf0d56111c22287e911761fb2039c133025e0154068873b0c7e1fcc1ce81dd025a02ec0eb85f500e6116c30181e9024603942d78449156a18443038249081218b435585bf0d9e161205dc12f00aa034423e82ef0176148c3f940bb80e60154068812f05ba17c42f7855d0176181c07b84490fee168407140f780aa180c099812f01a21cec1ce845b024617a205dc2dd0be204cc09780d10e760e740ee85fb08b6180c096812305ca04c415381350fc202ec3f780a5047a27e41ff85890baa280443980e481c704bc37d82e5089211143fb87ed048e1752039c133025e0154068873b0c0604b416682b30212041415781d70fc218fc15387f30c0e0e741cc405580aa11f417780730a462422039c13100aa1e5c039890b08120924071812f0fe204cc3b4812d107a048c17282691316174c2ea810d01ee03e2086c71b025a20f409782b30446075a07cc10d073a077407c862c821b0774086426983ba09241498269021b043408582d7015201da134c29308a60e740ee8409049218b4239810901b601da039c0e300aa04c43cb812f0fe204cc3b4812d107a07a423c82eb02460b941458073048a08f4120887111b6233c25982a71212075c1ce846104d217542c784b71316157447b8453080e0f72134c1310f2e04bc3f8812d107a048c29c854b0a9224044c5844f08060d12071c0550e3604b441e81e9025e0b942fa85f712e2075c4c585a101c501ce02a82a5051601cc09187810c5e09a40a9887084d30154152828b00e609a2152c12d107a04bc15982af03ae0a9c46d428b825e01543f8812d107a0b941458293119e178c4c5426982661da409182d7024e12dc47b4127815218da039c1330ed207640ee88710966242202ac1e9026604b4091812f0bfa015406782870e9e01cc232846d08d2100c1ff84070812216442d884710be049c09a81d704d20a9431081d903ba204c25a885c854b04b412284b7102509a623c82eb025a1bc437485c30aba) (ReplayFast.packedGroup 6 0x15c0ed809d0eed015e09881330e6204bc3a2809b0ebd015604b888303b60f0a01cc47d025e0dc409980390316010c010801b00ca0e2c097803903160dc4099812d01e201541348a0f0086008450c804b06ae0ce434189f300362724145876502e2015a032c12d025e03c402a83710072062c0998043003627240108a1906f6288a01cc371051609a4096812f01e2015409982e505de0abc0d4803906ae1434010801b1432272450984a100ca03ec3b98379142a0d0c4be406580aa04b409780f106e200e41ab850d0042286419b8a2106b60d64145806512ce04cc09880fb0e7e1cbc05f876481f700e41b883570a1a008400d847d071502fe154845b050e03ec2f28639109e02fc087403986e20a2c02a812d025e03c409980390ec61dbc286873d00420edc50c403984d20b9417782af03520a2c02a812d025e03c409980390ba628b4088813503f707ec2cb85930ed907ee3b585990f0905d623e82fb05ee0db2088c055025a04bc0788a2d05ca174c1458a2102661da43bd85950b721df4513852b093e085c0fd82a70aa900e6088817500720a2c09986f305ba132c11185f0807304441578371007209a4096812f01e201545078a1906761a2c3048173144606bc099812d068a01a44e4417585160154096812f01e209a4507813305ca11f417783490efa148c51184cb04d61de2088c2af04d20b9417781a9051604b409780f100aa283c032811102e909ae18a8a1882eb04cc097873b0b2228840ba864d0c0a09ac14984de84d704cc097873b089604c4396845b08f203ec31c8671086a0ecc04d809d0eba1d9c10b83d48223019422d859105160154096812f01e209a4507813302620aa4088872b08960a1c1ee80fa8223019422d8591055e09a417282ef03520a2c02a812d025e03c40888a1909960d24135844b050e03ec21b86710c7109ae50c82fb0552116c2c883ff083a10dc34f866504d51076099812f05ca11243318748822309a417282ef055e06a41458055025a04bc07882eb026611f416e833506da0edc1ff81110892111421087490e8223141e785d487ff04cc09782e505120a0c3a48737042e1752088c3b700ca116c03282a905160154096812f01e209a45078a2112ce04cc091847d05de0b74088884f0a46288c3a38345062a146428d81130e96195c39c85f107fe15d43a1411180aa04b409780f104d2283c0888064876f0194154845b00aa04b409780f104d2283c225828701f618e44278111876e0442157c37105160154096812f01e209a450780650266012c3aa87570e6a0d5c154845b055e112c14380fb0b220f7631c884f0ce2044421b83b7868a288a1b8c055025a04bc078899e855f04cc17285d3145a165c3ac428b80aa04b409780f104d20a2c1ab8133025e0b94177899f1426012c0d482af12f90a2e096812f01e20154032813308fa0a2c0c58a09133e012c021801b0042272450c836d1836014409e83390d0e1a5c0ac82eb05ca0bbc16e8a0b095a285425583210daa28a429f83db07d60f1c1db88c4855f04cc09882390f461072145c055025a04bc0788269141e0194099847d05160abc50c8371136a0f744e442af825a04bc078805504d204cc17282ef055e06ac01e8a12884f04cc098816b00210abe096812f01e20154157899e876b04cc098832f00250abe099812f0042010a03bc027026604b403b428b80aa04b409780f104d201944cf8a0f0a1a006c01089c9136a2862134c12d025e03c402a8133141230244cf413585ba17ba07bc4910b1212e2039c4a314510196032813501ee04b409780f100aa167c2d086c7142501960398269050e04d407b8065025a04bc0788055144204cc16e8a230be214b42d984cb099a2864507828b055e13541a289c9076a0f7600d847f06ea01dc39343b5825a0b9423e82ef06e206ac40b434586f606dc39342af826604b423e88610ea2112c31e804d06f60e2c42a428b850e04cc09682ef05ba135c0b888610ea2209c225834484d301cc096883d089604cc3a68701026a03dc032812f01e2015451082dd144617c411184cb099a168450c8a0f10860a4c26a84d718260dec31e42238a5a0b94134413581ee019402a812d025e03c417283491446132c2668135108a142c111881e826b04b409780f100aa019407b8a2305ca0d24266807302660bbc16e8287026a112c1458753055e0d160e4804d0c790abe507812d05ca0bbc41481b502e2282c40e887903510a2e2828a2284470bbc16e81c9044611fc00d899e84470bbc16e81c50a2e11f41c38a130a3e05645044135944604b4282886281ef0154096812f01e20b7451680f70bde04d42cb859510c504d64ab883c81ef04b409780f100aa28b417285d305ba218442185990bde21b205dc8c5085a2862032c055025a04bc07882e508fa0bbc03285d3145a148c41f885d0b2e219a032c12d025e03c402a8a2105ba02ec03285d701ee06bc2f88a23026a14b42db85150b661ad435b84cb099a2fdc3048a19141e24fc19c40f7825a03dc31f882481ef019405d8055025a04bc078813305ca11f417782dd0a4617c441f88530a5a04d42db85b3099613341c580f7141d07a6025899e80cb02ec02a812d025e03c409982e508fa0bbc1a485af0a46132c26685b7107e214c507838b00ca209407bc06902e2006c0d5881a80cb))))) (q (q (q (ReplayFast.packedGroup 6 0x8f412482410fc601cc3ef82a703ae11842e186ab0aba100c30b858e83b704bc07887f1025a1efc15481310f1604cc3a280550072134c091847108d60e5c1ce8761019e13cc27780bf0fa2076c2e386e90c42091412487cb03d312cc03941db80aa04b409782dd0b2207462ca818f8bde075a078c05501e202642fe41098a5a16ca07cc03908f20b940a885490aca1742078c1310f2e03c403984090bf207440f481330ed204b441e80550246063c48481dd073a03e408481050731063e096883d0e36015401c812f05ba063c15981d7017717bc05d85f0831f04c43cb80f100e610240e8818f03d204cc3b48039024617e426985e70b0a243436884f10c42075443f40f183a2063c0f481330ed204c402a803909a6048c15280f112d6044c48484b3096200644c840f180aa0a940e8818f03d204cc3b481310f2e04b441e803909a6048c0978561026a075c2fa80f11212077407c862108d2100c37489010b92151c48640f1825a04bc02a80390ac204d407881d683a304c43cb824900e6091443882d30966076a0c7c03905ca14e40c7890d0ba2131409887970e3611e404e890107b20f5424c85330919063e0e880730a76240411181330ed207ec43f81d50a7207a401c84d308f20f6417f818f11ee049c32d41d182661da40fd887f03aa074448485f703d204c43cb805502460a9425984b110e223dc122812705ad088e47c81330ed20e5c0fd887f03aa1a420fdc53902661da417582e503f602fc11181d903ba21c448484b300e614f447188ce844700e40e8890909ca13b4098879708f2027448083d50a6e043a0c1c39d030507ee01c82e509d2174427b871b17fd07a601c82d1051e0a4c43f890d09e2076e48481d182661da40d6c39d0072134c0c1c07b015223720b9c5c9072e1962089c1dd073a19ba088c12f02661d143f88055007207540ee87cf09e2033a071c4ef0bb903261ce86750c8d027e02a809f0c0600e42b0853909a604b4097813503ae038c096812f0f660acc22d81330e7604c407285dd0892170436e86e50c621af42e1855d0c8e03243f9409f8072158429c805509a604cc096812f0262034c06a8733026a075c2cc84590556027c3e2828902561b7437286310d7a170c2ae864701921f0204fc12d026204bc3c385470a92027a07dc12d025e015401c8561026a075c2fe85ed0be5033e096812f100a033c42e40f18b1204cc09880c9896612c400c8997132a17644c6407380aa01cc48540bf80aa04b409780c88113065c0c14073825a04bc3004055807204b409780f1133e015426280730a5a16cc05d8133025e000c04440bb8a5a3072044c04309f2011203bc039098a16cc2da8075898a13d435440658b6616bc29685f080ab04b409780f10072015450785ad133d015e099812d10a21dcc02788ae80ab01d4096812f01e228b417282dd0bde015c02a85d100ca01cc03b80890b3202ea03bca2305d604cc09682e508fa0bbc16e81b7139201bc03b8a19070e01a42168001118a14bc1f583c4817702242cb88ca80e704b409780f108dd0196096812f01e2288c039812d025e03c4513812d025e03c4511853100ca22fc43181b5017608cc5054065825a04bc0788a2300ca06dc4744065825a04bc0788a230bbe17844b3812302620194044883d0f2e24340e881b50b76044c505823311b50196096812f01e2288c01c8595117a05c428581b50726256450584e500c902ee098879f025a04bc078820b11d6023c05289dc80eb04b409780f102de0bbc16e81c5141208e44be406585d60b942988233040a082c00285671206087202ac52b00aa00e424b812d025e03c403a871b00ca123427184e5017e21fa03ac055025a04bc0788a2d02de0984096812f01e202ec2ca8039092e0bbc16e8a230bb201d451485890af208cc50581c5036a1c4445e84e1091902ee01c84970a7204bc26987251016123405d895d08a606b42e440bb807204b409780f10266139c05d4075825a04bc0788a2300ca11f42ca85d9145201d424682fb05f21c8c1c385090e4101d6096812f01e2288c01c80fb00ea05c4285889109d2256207dc12d025e03c401c84c7143204cc19d833d06ae14244ac80bb89d207a203ac16f025a04bc07882eb05ca0bbc16e86870d161a5c304817300ea071411983270afe24ac4624075831600e4096812f01e204cc45e84e703d1019601c812d025e03c448789090e3612342638a191446142c2848bf280ab00e424b816f025a04bc0788a2d05d60b9417782dd0a5603ec505806500ea164c05d848d098e286451181c5085a06d44528055118902ee17582e505de0b7417d82fd017501d6505816f05de0b7451181c500e90196096812f01e228b42958039092e0bac17282ef05ba0194096812f01e228b42cb859901f614ac1728055141605bc17782dd144607140da88ca81f704b409780f1145a14ac01c8497025a04bc07882eb05ca0bbc16e80fb025a04bc07882eb05ca0bbc16e810f118a10b450c82fb0919043e17e848c81f7131c50c8a23085a2314193823300e502fe0c58133025e07a202bc12d025e03c4516813305ca015c0fd85d10a5600e4172812d025e03c4516813300ae07ec2e8849705d60bbc16e805500cb23142168a1905f6131c2464057825a04bc0788a2d02660b9409887450e621da43be85950ef6) (ReplayFast.packedGroup 6 0xe409180bb01521f2405f84730d56036c37380cf00f61f32067c0bb025e134c17582e509e203942c388e30fb901ee099812f0e76075403d40bf80e6015404f80d1025e02a43e481330e760e6c25a87e6815300e402a807301a202ec099812f0e76116c03c8603049210242fc812d02460b7405483970fd213bc07280bf0b22164c0c740bf81a204bc099873b0246180c22d80bb01520e5c3f484ef01ca13cc3e881d909a6029c2e381050dc618a406040bb825e112422380e509de1fa2054c1d900ef01dc43740a7826604bc39d84d3024611ac1cb87e909e613bc3e880e50c421ba42e3409f80aa01cc301803908f204cc096812f0e9a1ecc04f81d7019e02fc1cb839d106a20fc27785af138202741b583d91071027e096809f102204cc3a6807900e6015401c82dd014e0e5c1ce8835107e17c42f784e309de0422053c603025a04cc3a681d9025e1ecc2258701081217e4269812305ca0b2c37484730856040407285d10b3e307204fc12d0e0204cc3a68055007204bc053860b03aa03842798835072e027c06740a780e604b409787b3089604cc3a6807900aa180c20485f90072134c09180a903ae116405d80a71065033e02a8073025a04bc0eb80bf08b21ecc22580790c0610242fc803909a6048c17286ab0dce040407285d1098a14d42da40bf85ca16442e885dc814f04b4099874d024612d405340bb87360482054c12d0e02027c01c40a7819220fa04fc2dd017501e603980550072134c099812d00f20344069874d1082027c25b84b3106620fc3058647024e1b0204fc07300aa01e4068812d01a6204402a807300f2034c09680d102661d340ec88410072134c086807b025a04cc3a6810d02621e3c0ec861d015219cc3608129107e12c4078883280f301cc02a803909a604cc09780bf013e029c06786030e76041c03c839d07361fcc25887e680f304cc097873b0f92076407c8078820f04cc097873b0f920764122812d0f66134c026810300a21fac08387f30c8e1b0c3258152820f04cc23e8131096200641c6897901f70fc418940f9826604bc39d87c903b2187405486730d8204a43f984b10fce03c6203831a819f01cc02a8133025a04bc09880d50e661e1c3d4824503b2033c3e084b100321ed44c680f10c92054a078c12f026604b4399839b02621e1c203847d0152199c03c8319009a0c2c1be838d0f71033e096812f00aa01cc06a81330e6607640d640a78072134c05380f1026604bc39d80cf0fe503c603980550072134c099812d025e035439987c1019f07740c140bf825a04bc30380d50f85027e039847905d6027c2c740a7825e029c25987f4814f01cc02a812d025e035425987c280e70154099812f01e21fc43a2807303b207743e580cf03d200e4078807300aa04bc3f881330e8a07740678111017e07543e784f30ff611441cb84ed09ca0b4c16a812d0f7e04c43c586ff09a6048c20480a70182029408387e30d561b9c2c387df03ee1232053c0f100e6044405f812f02661d140ea87cf007201543f881dd019e13cc3fd845105a2134c31386e103a2171a03bc1030216187c0604073825a04bc07887bf02621e2c09987450fe21bfc02a803900ee029c0268103009e01443ec87ff005a03ec16782830fbe03e40398409018200e409780f100ee1fc407d8055050a1f3c27880cf03b6134c31586bd025103ee096812f00aa00e407886ff00ee029c02687bf02661d1402787d900a21ffc01681d70bea03ec08581030fe20aa4098878b08f20bac091810f00e604ac31187810c6218a42e180c10aba100c2c785471001043e20482490cd900b623e82ef05ba17bc0e4838b00ea1314016835281f704bc078812d0f7e015403b87f1055204c43c5812305ca03ea053c077025e03c43f88055025a1efc15481310f16048c17280a701f7164413185d10a7204d40eb85f501f601cc20482490dd61e02053c07703b604bc07887f1025a1efc15481330e8a00e423c82eb024601e405481fb014e01cc2c7812b02a215843ef897105060b5a053c12f026603c43a281db00f202a403b87f1025a1efc15481310f1600e423c81230bf209241cc82d701460294053828505061f8c40187cf0fbe0fdc27484f703ee043a0fdc12f026603c43a281db00f2186431880a90fe204b43df82a902621e2c02a855d03f601cc1cc80a5014e041c3f188030b8615d40eb41fb80ee04bc07887f1025a1efc15486ff0072048c09581fb05ae0a1414187cf0fbe13a427b80f90ad212320fdc12f01e21fc437f8055007204b42fd85f512e2033c0eb84c50b3e13ac246412b826204bc078878b047a09043f187df054e03e203bc1db025e03c43f88055025a1efc15481330e8a07ec23181d100ee075c11180790c3204ac31889308257074409780f10fe202fc14485f7025a1efc15481310f1600e4269847905d6048c30d80a90dc20b5c09582490a72163c039422380ee16bc096812f00aa07ec0e880f1017e113440084510ec21efc0998745007211e423e804d0206014450387ff071a0e2c059836307a501de097812d00aa02fc0fd84510ec203c437f82dd0be217bc296807683f702fc0fd81d18b220b74096812f00aa02fc07881d10fe107ee09780f10fe20a242fb81db025a1efc15481310f16015401c84d308f20bac09185c70dba1b9c37486310c42)) (q (ReplayFast.packedGroup 6 0x4f206cc10301b10a4e2648292821f10bc3cd810e852f0dfc01742938002065c19f428f8c1204aa146c42f17850a2e25584a717cd09a61348bc48513121c2c48c2d0b421552143c87905ba0bbc0e441578472055a141c52505050a162518b90850716242ac426b832a050203dc16b065201ec0a8426989462f1a0fac159029607d409f42658b12050402ac0550aa9098e2518b9684c3129c5b741998332060212ec4cb17fd092629a8c0c80f701ec25f415785e2223c0ab8929029604fc0ef82bb04a6003a122c38505c1090e43c8159027e0d3409e4241819a065409d421b843605020ddc001032a0c040a081f9042606ec0c0423d870600ba114c33b05e60362039c073002904ae217869b0d1619e41ed812a813f039c248809e8447129c5b64221894e2c7210fc09f01cd02ee1c280bb05d907ee2518b8a83ef129c5a641cd86ae07320c7c495031d07a62568b7083cb01f402141dd895a076e2528baa83b32e240ebc4a716d5075613d818680cb019400a41d3818a00420e8c2330ac506b6160811c831f124c0c6c4a51701031606280c7083600520c1c40b07a504466228042813f0b840b081490296027c08841738f360cea0afc3ed0625054e041838a8093010c356804882a30ca400b413b825e04cc0214135846a315a004c2bb001104ae352833c825305840a5412782be011a091c2b5024504961aa802e82470adc0a64121849e031a088c30f02220c3c3e984c0822711044eb411183ca1302086c0970219043e217833a821b08cc103410b82c2005a084c4af0af5041e59684a51651041604b82068203099c5f540f9885e0cf2078c27b00e9039e1948312816b007405a40e5893e0a82071c2b7068101461cf805081c3093409d40898992022206ec4c70af9036e29b890681ab0cb42a040d38a5608a2068c0210aad033e29785208193023c12140c1804a088205fc495051900e624d80388177009c23d40a989360eea053c23906bd027e2078124813b126406e409b80522692046c097043d01ee12e80e680f314dc193407789420c1203ac537110501ce0038013011a019612c80c680ab0a8c2e9405188ea0e841828303093a0f52027c1df038500e60d2813c805b04b409782dd0072015402881d7005a17bc2f884c5021100b6096812f00aa01440eb8073005a0354069803900ca013c214846708c601e40988787049204cc39986f90bf2134c0918135098a167c03a848d0f6e13dc070804b13660d7414b86931352099403d40658b2204d2027c12d025e015402881d700f201cc01680d3026203543c3840902661ccc2fc803909a6048c16e80770592026c02787c50b8e1b9c3558397073a1edc3e084e300ca17ba027c03900f217e402a8073005a034c06a812d026204bc3c3840900ee0b2402881d70136027432e8265059a04cc39984d30246013c33486bd031a038427886470f81026e096812f0df20b942248447088a1f143db87bb09ce01d412385d080ef04b4097805500a2075c03c8073005a034c09880d50f0e102437c85f900720b7403b809b01c20a1404e8449088e1f143db80750bdd027637484d3025a048c09784730b8e013c3e2409b825e04cc09687330246026c2398397073a1edc27987c0813704b4097809a80ef01e402a8073005a034c0968131025e03543c3824902661ccc2fc8039024601ec07080770137112422387c509f21eda03bc055025e04b4039802d01aa048c03c85f901a604cc39981310f0e092403d80e100a2075c37c803905ba01dc3e284e909ee1aa42f7407b850a0754310407780f20154039802d01a604b4098812f01aa1e1c124840902661ccc2fc803909a6048c14485c70c421b9c0ee81d50d561f04070839709e61eda028c07900aa01cc01680d3025a04c409780d50f0e092420481330e6617e401c84d30246166422c82ab00a21f1422482890b8e1b9c37486ab0c420e5c1ce81d50f6e1f0427980e080a300b4155807300f20154069812d026204bc06a8787049204cc39985f90072134c0918051088e1edc27784f90f820384142811280a300e402a8073005a034c06a804f055611642cc8079025a04c40978787081217e409186570c6216f2027c12f026604b43998397073a1edc27787c0805b01cc096812f00aa00e40168561009e034409a81d708b204cc3a6844b0a7201e430184090bf2048c03b83970d561b3c028407780e6015402780d1025a04bc01c802d092e1584380813503ae116422580790c0610242fc883500ee138c04d882b013a12342a1883880ef04b4099874d024620fc305839d024101462af8394809f04b40978055007200b42b0813503ae01cc3d9845b02661cec29c80790c06092420485f909a6048c02780510fe601dc16881d50f9a13cc27887e902e6039203bc12f0246180c099873b025a1ecc22d80510fe60acc03b8397014e038c3f4405183ba0e7403b404f825e015401c802d0ac201cc2238423084a1fa454f8363150d00b601c805500e602a422480e5013e034409781330e7601ec3f9839d03ba1bec03c860304921024269812d01760134081804f00a203043ea87eb0c5600b435e81d70a0a147205dc133025e074c39d40a9826604bc0398055013e034439d807b0fe6116c03c8603081217e401c84d30246032203dc12f00e6015404f80d108b601e430184090bf2) (q (ReplayFast.packedGroup 6 0x284c00d80b281d70ec401140c18bb6109c4c140b5981228d201bc133025e02d401b89ac816b26b4025c133025e012c022801f004502ce08189d080a7025c17e80068053015c05a83570052069c4ce4029816a0d5c02b80c1140205f424e830901da05dc02b817d016627140608a01093a0bdc07589f1078e0f3c4fa802902f6277421f842f005a05e40298375068e0924503417780ae03ac0bb417d80ae27aa059c0eb016605f2076c057016a0d5c099812f01d905f602b8177816a0d5c099812f004603b6025899c81d7015c4ce80b506ae04cc0978036816b015c4ce8057016a27c4099812f007a27aa05ac05701822804099812f066a066c01180b501d6012c0768177098a04ec00d81a90b4a168c01641778a4e11f4246817d092e0db2076c003027503ae02b899c816b066c02b80eb016a2672075c19b066a09fc02b812d025e107c21e833b012a1a2c30480eb01da09c44ce40eb80ae09fc4f38133025a097c0758177035e075403489c483ab015c0db89fc8337015c099812f133a30244f040c180ae0bac099812f05ca14e40cd899d0182302410e40c1826604bc02b899d0a720304010802300960d5c00d82e513d60dac2ea81a980ae27e44f889c513ce11f417782dd13fa0d141c5852303920dec0db85528183015c099812f027603044f5419b80ae27ac02b899d13c205d60978133007a12840a08c09004502ce01280b2818300f401140b3816604cc09680c102de0e9c1ce80b3826602cc09888ac81df14d413d820a819309ec03c40b3826604b4060840080af015c05989b1019225ca059c08f016604cc097801f008a04ec0cd8175000d0326194860c80af0c340478056816703240598a31011e015c18d40b381de008c04780b3005a04b409880b703e60752077c08f05f602cc016812d05ca0b740988057016e07fc077802b0502132c3ad8c1d0be20a6209bc1a9076d03be059802d05ba0b94096812f011e03bc14084cb06a60bec09880b703fe015c2f885ab091a13d409b82988167023c02b80b305f6023c31d80c9134e12ac0648a63094e2ae2059c0c9025a04bc059843f087a144462b801d046a269c18dc4a709562ae2186c0c909b102ce096831b0166032427e4287850e12944eb42a1892a0a82143c377061903f61b180fc83730c8429f41ab864203ea02bc12d02620f4a011c2870046015c43a827e80af008c17e828705ca0bbc299809707b9008e0d58287004614d402b81b907da07d624a81f483730a1c011853505ca0bbc1cc8003003606e21f6c2e505de0be41eec64f0371008e096812f04fe10f4049802301dd0f661f083e515510d161a289f0850f015c14381aa87a708d405b43bb86ae18921dbc1b314e10dde1db8a8b06ee2a421dbc37906fa2a6a0d5c1ab08bd09fe17282dd07a506ae0d58133026229fc3d1898c83570be402b82e505de0b741db827f0036008c0d583bb0a6e240c26283d38502110c01643bb876e09fc01182ef05ba0b9400d81ab05f210fc0168281054714d460e427f84fe0a8a1dbc27f05de0b740e28133025a01a4151c4a7139909fe23e804d07160c4419084a7149906e660e81aa83530bac17282ef05ba06dc0dc8a48834f04cc09780010089015e13f82ef05ca069c0d48133025e0edc0228003003a0a8c26282030919014e099812d00a6015a1bbc37706f6274a1dbc2ef05ca123c0d442a3888602d213fc2ef05ca069c0d4836b146905ee096812f01de03b413f843c805305ec01482a2876311f4492836c874f143c528439d895a130a1cdc477130d02d60168479025a0b9423e82dd0502024c05a4399826604b423e838700d50d164fe89e7068a2712101c479025a0b9423e82dd0a6a14dc21e802d040602d414043978a62081a1cac2b905010e4e295889c86e3124c25f435d86ba031a1a5c34b00310bd606d82f5064d052e0a581e102990d7e12a810486bb104420b83c086b707b4045435996562cb41bb8b2886ab12543f24271803a008422141fd84e207f2155c34d16be0aac5ee434d869a2f8c2198b60869b10bc2168b628693128409e41f1876207c21a0c01f032a06020b1c16302790396295821701c90b5624a82d483ab12540a040098496075400486be867f124c19584bc866f0cdc5a88b4b085a2d2219bcb93086610c45c6428d851a2f245ab8433177d0a361468431085a2d52146c28d16b50c9e29b809707850c6e04b83ef046a02f20c9cba907922eb20c3c1930426061c24081408633047403441058a6e041218ac531041507c60f8808681cb0394104412588160492055c0ab18650c3e2528ba0815702ac1844201840230ca181c36506090bfe5e981b9173d04de24881368483007c120425d85f60972166c49105990abe25682ae8527126c149410d8a5e04320eac4cd03a90a262488288847f0bec11f42f3865212fa178c3ad11410bb62528b7085af0b5c24882ec8487125412142ed843e123c16bc0e70652058425f840f07ed033600f80cc85ab05ac09f42d3804a061a168c2fb11150b3e2538b76859b14942024241899a09020f7c3a903dd0b2e25f81ef83de148a164c4a5179d0ade2528bca85671b7c5dd82af894e12ac5f242ab88622f7a154c5d9074d0a9e10b80a8854b12ac2538b9a82a3128c5ce40af836e22c203dc07b01ce05ac0578150854710fc01642a182b2) (ReplayFast.packedGroup 6 0x7dc5a24017865e005a01bc531046a0fc407d8109006d002600480ee83e3007c44f40098012001412440098a6a00240018248801309ec00482088197032c18941b1831e2ffa096cc23036104960c786d2818714c4119816c80a30c8c0284017802e030c140405186260144092405d82d60b84096889901ca01740f8407580ea090c5af41f38b1204de29b82fd091a025c0ff80790af20ae42d381370729032e065831082b70fac1434075825e2d7202dc10500b601d2032c52f03e5004e0328012824f105c2098012810302040ad8010818f11d406340d1894a2bba065c3e7019501de0cb82d28043008403b8175024e0ebc1d28225060901de21c807701b608f40684291831e0c22147c381005d0a1e29b809703a90236209840d01190a0e0c78304841b08341f380ec841b1c5c10641e785c6079c4bd406d80da022c45b82db0dd9036613388b10ca2036211cc027047107fe1058295040d03f60ff800e81830d8c07e830901820f52140c3d51865093620a808c836308440d8423b8a6a082c1c885ae83fb025c2ea829f03f905b60b68206828f09340a3404585b60a02021c043008a062c1dd41b183fa06c4113800e8343063c5fe8303034208ea0e1c18f17fa070c181418f8926063a140c1ed0631087e1bd86a083df0c44028838a83c70a3c458409f891e027a0efc4a716d1063e24a8add092212540c78b7b091e087c5b481bb894e2e02087c357021d06d62518b82836712fc0f784b8834b06940da8b26834b0bfc0d981b7175505b6091820a828f07840a3816c830f077c0f1811082f7082402d839680a3014438b4133883205ea089c537037500de04780368073128401c40df812604ca04ec26d030d01ee24a807a812b12441414077812a044a01cc09d06d6069401c80a9096a13fc1a480df00ee0dcc25a850084ff003c05a8165069103de07b8304848712945b2410d8afe15e4121810c84e312b45e8425f895a12ac5ea4215859612e20dacb31036a2cba0e1c413005d057e0af81c317760f845e341c387c60f945d9414b96b212945a941458cc20ab40a2410d881e00ba078c10d0466052a064c0c9001203c201bc2f9046a14c401b81c3091908461088215001d047e21d88d90cfa09f462b85510b5e0afc08f85f081fb0d8c24c80fd08260c2209dc80d04ce04ea01fc0ff0e520cbc1aa82d502d600fc00c82551165096e5a084a5025a2cf202bc49b0b5a015c4894253894a2d020d6c01b00fa0c62016c16b065e00b2097c321025d01b603581ad00d9017e17c82fb00be0e22127c0930045024604885370462052c103424388ea0fd211ec0410609052e091807881d30dfc38b40c1804e03041c080e882470a54091814b0479049e0938044847b094c007423b863a00ba07bcc3301ee0ea4060423987020d42097c493062604bc188422589020d42106c3e7005d080e17d863a8403003c05a81ff82ca04f201ec161007907ce1f581d5878215dc0d0802e8387121c2bf82b907f105e620c858e8263124c056c0e70e520b842058131005d016e15a8141027e0934056403d82920bdc197872901fe00f400a83ab000e016c019817883770d7420b812106bd06a61b580fe834f0b6417181c2833f0fa4017419d86c205d20cdc017116614fa089c48308720f142418481087200ac08983c282fb0b1408e414584760514112417b88ea103c189838c82f3078c043417789262fec28f825b0d921b52011c02307250376074849901ba00c407e4175879600ba0afcb3d16860f7c59f4047873e011a09dc6530c6a035a09bc4cd0bdd04ce13c820a82630e7c1958304825f0c141cf8124825b0be41aa849502d601ec1fe80e586520052055c0ab0781008e01180e48157008c055412580460802089c0230249002601180088217008c12140ed80460a5a075c0230525033601180cc81c7008c0dd40cb804608f2060c0230b3502d6011819c8167008c0cf40ad80460a4202bc02301c5013601180ca8083008c0204031804600c2017c023005d003e011800e807b04a408580ad049e22ca01bc235062900b61a4849500ee13cc25e40298646057a011c023076a00da011c97f009a00dc0978133007a3024011813b003600a41da89768053013401b812f026600f460480230276006c617847d05de0b74016805703860e2c0144057809a00dc0978133007a302401182a0805300a4175812d05ca0bbc16e8a551416292452e837b020606dc410402d806e00b40268133025e302401e80230276006c23e82ef05ba04c40a181c306360e2c09b805706ee1e4c04c87d680af00dc025c3eb0da900b605a80c10472015c23c8037025e04cc026803d18121284011813d185e04ec00d8175087e00b40f9821707aa30cc05983f5096e0c5c12f820300960d5c2bd820d06721a0c34586770c1203ac53489d318022942075c02907b20a1a060c037025e04cc026803d1812008c250817508f2085c1ea8c3301660a841cd40b5806e04bc099804d007a302425080230276006c0ba8479042e0f5461980b306ee044a059c321006d01364d1842712e500de01b847d016a0dbc075813b0166006c02689d0816b04cc09780c1016a26b2060c9ad006e00841b380c0809b0134099812d025e0bbc16e8131130628d4604823914ce070c52681b30f5a02643c640b3805204cc0978c2f0276)))) (q (q (ReplayFast.packedGroup 6 0x4a4095c11304bd04a604b81130a6e125402d8213024a08bc105827315e1008604b8537094200840554127812e080a03dc22f00f5049624a805b041e0802061c443018500b601c84a10059048600780b502c5044e24a81130242016c1078213000e0abc067827e824312540898537012e02ac17e848d004205bc01c84d08227001c11e407b84ea082a016c53705fa01ea00ac02d002903160b5835505aa0a6c089813904aa031200ac16b06aa0cbc14d81390029047e01680dc822704f414d8139002104261bc837b17ad04060c8813d03c2060207ec49504d503ee05a813c81b3005c06c40b3816603f2076c1af068103660b5832f0335005e250816b002d032e24980fa80430d9401040c3800e0bd2000c1c3000102e617e811e813f013404f80af801a2dc204fc1bb094e027c0988ae4815b0de41a3409f809a049a043c103182101fe00380e8809b039405680b1009a027a018c2f7185100060c78001129a0d94018835280e70bf429480b880a300345c7403d807a012e0068b80807b04bc01e4045839a0cea01bc1a318a22032019c07d03a500ae01984bc803311d4198807f02420062012c4750b160cb410a400d894a003400381d9094a003400380f103f500360068261001a03a40158037004a2b8c0288b7e804b0034074802b099e0094131403783a2098a006c4a701d200dc025802b03ee003201bc209001b003401b80e9008a03b419a80ef16420dec35083db03f901b60768b7e8057129c074802b01da012e058804b16d1014619181ee805703a401584cb05f206c2022c02b01d203b45be84cf036a009617c8124801b129c01b80e9005602ec07780ed00a201b45b48025037e01142d485630d461fe4115800f063209b41d7800d03320d6a036c10916d101465b681d1050900de01580e905f2156a015c02b16fe00ac074813115c500ae039811300e6077c0748073006e00ac2538b77168a2c7c1338431036e0aa406c8b7503562cca015c03700e600ac0ef80e9059e129c2168b1f06f6172c5b9849d00a22b62015c07303be01cc01b84a701d22db40158ad8806f01cc0748087006e044c0ef80ef059e1a8c09583230c12040456c4037810e01cc074803703be028c124806d044502162188132806f03a40578085006e2cd2057c0e9010a09240d58b3700db0e140138131034201b2039c0e900e60cd409480c301de0cdc057818f16f208e456d40af81de032c057812f046605340d78b8501b22c82057c0ef025618240a480af1739052609983e3043e2c92061c0930186128c5918b9d06f60ac41ed8b8310fa2b9a094c07301d2021c0948335066e03bc07480cb029205440978233170a05340d781e282a304bc5c1414982662e140988ae88267099c28340cb81de032c09782428197030c0998b3b1672099c0654133818604ac304868d035e22c40a84087810e03a2094c12f16f1021e17c88fe807b03945bd803d010d03b6058813101d30394056cb7b01ca02b4058cadd025e021a056c03d03b1021e0728ade810b128c1528b7480e70394058808500e60134585803516f502160438085031e075c05681de81632e1c04f8ae0810f01cc043824516f5021e01e807395ba2b1c0d08ade805700ac17d80e902a60c8c0d086410506063c03980b1010e0a040f6841703110136170804d026603b2093c0e503b1044e2538b66821308c42b140fb865a162c0d940f78c9e2c22072c18d094a039401e8ae481cb12940f440dd89260cbc07f80f70366162c14040af969e02bc59140c18002030406e40db88720c9c06d840b0056067407240e786ca008414840e5851e0d3a065c42d0bb20ef435380fa80e7049c03940b186460f4400983ab0475027e098809f00ba06ea04fc0650097012c07381290ae20132032c05d16d1018e0038b948097018c073832905c2012c0944063800e039c19482e105ae04a40b082df016203941a54007800e025c29b80cb03a901160de80450291012e0b082df00c6012a030c05d15d5013604f81088097018400c403382f212ea003c04b000d00a62538ace800f001c014805d159500a658480078096056c014800700662baa014c00702162b72003c097009a00a40c7871d0226001a026c04d00ba0192040c44301b5019604b80651706097404b8537050e05b41f38121010214dc04b816d04560be461481c905bd09762558b688497129c57a423b810e0ba40f688b3031102162538ad88067012c2558af6800f0be419183430f46001c1d58033010907f612586b08097012c36a411f812e14dc08f880f183a1a2421d827d03fa08ea03dc4d10919017603d82f900ba001a106c52504b9012e106804a83cf07b40f3404583c201120c3c2e3030d05ee298817a818312640604113812e044a071c18f01c5047e049811e80ef132403b405f874a017a12ec49504c9032e1f380ca849715dc1c5404b809616c43ba838b0746215c0bb424987061c5a121c08f166903de248832f01ed08f625384ad17ad054e17b8830823f203c21d811f0cfa315c13e823b049608742e781fc821f03fc087872881cb0b840a980e484730d0c38e810f878e043a11ac2f9054500c60188302844b129c2558bda83870d9411c81c28413063c12e41f7899a1b6a077cb4701de00f456a415d837a0572084c16105e503ee2ce833c819700bc19280ca81df) (q (ReplayFast.packedGroup 6 0x2c3c576802d00f6040c043822909b600da01ac04500be00d4030808f15da2c3c01f8b6a80c72b4c12d8b32806b023c022825300c601840228065094a00d45774065894a0174022801100c2043c577406380c2017402280630022043c5644063808a018402e80970182132c5898b17010a2c5406e8ac880c30114027405f80be04c402f804500c9017e022812f15d50176022803b012e2f1402e8097025e2ea202ac00700a9013e02a804980c22da2009cba503522bb2006c00d0025011e1858020801f03542508213001e059409e81eb067e00ba020c185097500ee085803c8067001c0104025800e00a2010c2af0091007e2528b12802b00540978bac802b0adc5dc401380c62daa008cba7178212940978bb08007193c24282f705fa020c05080090006059c03a831f003e004401d83d703261bf404c86f48007028400482fd01060be417d802100060fec0af801300f60e3c17c82fb01121c7a009c2f900420bf404180a10012000c0af83fb04b601f400a80950e2a004c1608703014a1bdc01982fb018e0e1a009c01314d5000e00a80210006009403e804100d2045c0544041804a01f400a80950142122c1618033008215fa012c0830142002402f4015890a122405080cd00120bf404182f7004a02d4090804f002a069c1eb81930e1e1c643858171173d008624280a1004205ac07d4021814200240418021008e017e2428489019a02ca023c00500fa046404a80bd0156104405b40158142121405a8121002a0502010c05f0066004c02f803300fa121424480a1019a020c00280470042025405e8041808205ac35d4021890a122405080cd01060082019c48509120284066803280bf0be417d838f0106121424480a1019a071c004807b01121c342ae80a302d603ec3848237039e053c38981450c89013e0508485016a0b9c090404785f2000c17d82c100be019c02780470711004e17c82fb071e01f4001838708ea0e7c1d0817f022a004a019c083000601f4535806b058207140c386130065022606180891761030e1be8379178102ce0e382f905f60e3c03d82f7174e0694084870c81570bf400282f907e602f2054c2fd09160be4001807d035a01a404a817d0219028602280a0802b0a7400a409580060252050c08305f202760728b6a812b0aec15e806881130dec5db4083890a055c01e408188ea163c05f402383ea008a03dcb27020e04c456840778d9209342c7407584aa096409f405d894a2eca019c2e903c200ca02ac1dd174901260248bb709522f32024c4a5056500b603e801b0866099c016404580520024253812f1701010e00480ee805b010c07a80d7027618cc0c58687008900a600480e8804b007c24f80b504360482010c0b502c6071200fc167043100760b582d5065e036412b8370802b006c0f2400982860054004849b003a09ec0cb80eb00ee0224610813d057607840e5401d80120074054820f04260054262849b046a02cc157853511a2001402a401d8012005411a82af098a126c29a88d1000a007435980550165007610780e1040d002600a801d092a14d460680050011007600a801d004200a400f401d804a01741578015004a008408f82d50426125403a805d00920074090802c809300540248021023e0b54109849500ea05ac0a1807b006604840e3811b04ee08bc2f582c680f70174016404985aa084c24a8075012604d402a8121018900961258025002e0abc43b817700f61f6a012c4a70042125457a84ad094e0094140832115f900a610b8495059a025401480490b9a091c2d2828901a6060c007816504a101ee24a8165027a07ac015405584ee08bc61040498a6a09dc1178204805300140bd401d84ee08b433d4015803a0054014819506a900a6041801c803f0abc0978224803b0054014800b831e007c04e8195019a09ac180893b090e007408881ed001e09cc1a081c105760124005820a802b005403d852b093e085c05082a702820154281849f041a12dc181822480f7005405580a100f60202055c0a1002a08f403dc02100f50286014808380ba129c2568b1c80f712845fe80f30605005603d80150103129c02e8af480f7005411e4075841e0c1a00bc495041e05a409f4015895a01d400a8217025e12ac5ea8b190072083200ac08300ea12b40108af3002e00fc00a4075895a0084040807b049e085c357818b015604bc03a8bdf055600de01b80a1027502ae281816b025e085c281824f0a5600841a680ab00722b32055c6af0942015425b8c33060a0f1c1ab817280f700840558017025e01ec2568af880f702ac03d8021002d01ee04084ad025e01ec56640ab8156020e2508021010502ae04084ad0156030c01f8af8818700fc03dc4ab00722c0c2168aff15f62c041e485b900f60ee41338ad6815700542568acc81070c840dc828108161b52040c4ad0042129c0978be080f7024c250853102f60204107807b04fd0206109826e804312b40108007044100562508014805b12b458d401d803a063c13c809d0602037c1a081010576003a010c7fd012e02040188021000e04aa010c0810042128402d820f042614dc04b80ab019e003c05a834903ce0da40ba4021804200b2040c12705fa04a408980fd03e2065400f82130192044404080c30106067a089c113000e09c2094c12900a7007c0294129800e) (ReplayFast.packedGroup 5 0x5740008161002a01dc0c78012802b0584115815d012212441088019009600ba000c00d044e0044026815d000a000c000807300ba01442684001801a089c008804d02ba08ac0488537000a001c03b800109261b1c01a8013028e006c045801d023a0c6400a8027070d0076002800301b602e4268401b8926001419581b30609000600682270022013417e8000802b01bc038801b06b5004e015801d097d00460028007092a029c0ac8023005601dc00880bf06920eb40468332801b001c0108045000e2c3c02283b3001a0014297800305fa1254468805b0426049406784d101ce004a002c015003e03c40228005007202ba002c01f008a03c40ed8004802b007c0788045002a2c4a00fc033021603940024015894a00160228005076600340038b0f0072004e0038012800700940018014803b0eb429140038216000a00ac03d00050046008849502b200ac17880811141004624a8041030a0bc405f40038006007405740038006014c0188bc48007000c024830b02960124185809d003e005402b8043006e004407c86870d2e258c1e381db0cfe00841b480cb005d007e00f801480631294024401f809200d40ed40038006005600f8048800700541e48049008600440188061032a026c01f8003015a01ea001c00315d50186176804980c204bc0244061961e00c45d24053800e01840298b0e80c312940298b128003000407b405d800204b202cc00103fd014600082d080070004001404b800214a41e68559081e0f02020c1550081010e000823e807f2ebc164812f177900de0448358806b000432a4031800200c2016c0d115d900160038004802708f45d2400b80120392002c10b01d10006000803b011e00dc004802c800300140008035099e002c04b8012800b002c04b8001006a133c01d818f000a1b4c1344035801600ec0008097006e002401a80e3162100d601d800b006e002404b8bc50002004401a8093031e01ec0818b11048209ac14681f901da016201bc097001601b201ac00b0076024c04b804316ad004e0c780050da60a2a005c013007602bc009800b0076000400ec18f042e09ac16a8ac88027004c00e8009000203a404f80350176014201ac0e9031e08e405840138012024c077400b8016004c00ec0090095004e005803b009d002e022803b015e011401d8001012e00740058ac8800300ec022800117460004022805f061d0006049805f008a052c01a8061012e004c0608001008a023c0c78ac9018a2c1a016c0631609004e032803500c2017c02e8045011e2cf40168bbd002600440008b0e805b00d40c7800517fd004e0168bb500262c3a016c267085e))) (q (ReplayFast.packedGroup 2 0x14dc0048079000609dc62b8059020a000424981370b1a003c10e40018002002c02a4003800a000c00684d10a6e0bf4468807e801b0004256800d1626039c5d540098002039424a8009002e016c007803b045e00ca004c03b00120152006c4a50003000400683bf0079000600680f1001a00141138011009a) (q (ReplayFast.packedGroup 1 0xec256830b005a00ec00184a5095a00045d580ff01ba047c1b58b0c800700ec0234001801201e40828123000e0084004800318ae000424881f28003) (ReplayFast.packedGroup 0 0x3b00be00a40278003025e2dac000812f0042000c08f8aec8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21117 : (runProg 6 (evenMask 217) (s21117,get4 s21117 0) p21117).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h89 h110 h111 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s21117 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5173,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u89 Z1296 89),Z6282,(R u89 Z1296 89),(R u89 Z1296 89)⟩,(R u48 Z2254 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z391,Z5462,Z391,Z391⟩,⟨Z1516,(R (R Z6556 u34 34) u119 119),Z1516,Z1516⟩,(R u113 Z2507 113),Z3661⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5733,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1759,(R Z6854 u4 4),Z1759,Z1759⟩,Z2784,Z4212⟩,⟨⟨(R Z1089 u81 81),(R Z5978 u4 4),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2007,(R (R (R Z7527 u18 18) u34 34) u119 119),Z2007,Z2007⟩,Z3052,Z4900⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5227,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1381 u25 25),Z6330,(R Z1381 u25 25),(R Z1381 u25 25)⟩,Z2300,Z3397⟩,⟨⟨(R u10 (R u2 Z477 2) 10),Z5534,(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨(R u96 Z1559 96),Z6636,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨(R Z775 u111 111),Z5794,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u116 Z1847 116),(R (R Z7085 u18 18) u34 34),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2866 u52 52),Z4632⟩,⟨⟨Z1138,(R Z6044 u6 6),Z1138,Z1138⟩,⟨(R u112 Z2061 112),Z7569,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3133,Z5051⟩⟩,⟨⟨⟨Z293,Z5265,Z293,Z293⟩,⟨(R u32 Z1425 32),(R (R Z6386 u18 18) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2344 u110 110) u111 111),Z3460⟩,⟨⟨(R Z590 u4 4),Z5581,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1606 96),Z6704,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u116 (R Z2679 u115 115) 116),Z3831⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5836,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1900,(R Z7328 u119 119),Z1900,Z1900⟩,Z2978,Z4761⟩,⟨⟨Z1188,(R Z6098 u6 6),Z1188,Z1188⟩,⟨Z2133,(R Z7608 u119 119),Z2133,Z2133⟩,Z3179,Z5069⟩⟩,⟨⟨⟨Z336,Z5305,Z336,Z336⟩,⟨Z1475,Z6440,Z1475,Z1475⟩,(R u48 Z2411 48),Z3572⟩,⟨⟨Z652,Z5679,Z652,Z652⟩,⟨(R u96 Z1648 96),(R (R Z6798 u4 4) u18 18),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2762,Z3875⟩,⟨⟨(R u116 Z1025 116),Z5870,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1951,Z7454,Z1951,Z1951⟩,Z3005,Z4848⟩,⟨⟨(R u96 Z1232 96),(R Z6238 u18 18),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2204,(R Z7778 u119 119),Z2204,Z2204⟩,Z3226,Z5127⟩⟩⟩,⟨⟨⟨⟨Z184,Z5185,Z184,Z184⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6294 u18 18),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,(R u48 Z2261 48),Z3328⟩,⟨⟨Z404,Z5478,Z404,Z404⟩,⟨(R u32 Z1523 32),(R Z6568 u34 34),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2516 113),Z3668⟩,⟨⟨Z738,Z5743,Z738,Z738⟩,⟨(R Z1763 u66 66),(R (R (R Z6949 u6 6) u18 18) u34 34),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2795,Z4284⟩,⟨⟨(R Z1094 u81 81),(R Z6004 u4 4),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z2025 u111 111),(R (R Z7535 u18 18) u119 119),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u116 Z3080 116),Z4910⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1390 89),Z6342,(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2310,Z3434⟩,⟨⟨Z522,Z5551,Z522,Z522⟩,⟨(R u32 Z1575 32),Z6646,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3761⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5807,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1854 116),Z7098,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u113 Z2927 113),Z4732⟩,⟨⟨Z1143,(R Z6054 u6 6),Z1143,Z1143⟩,⟨(R u112 Z2070 112),(R Z7590 u34 34),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3151,Z5057⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5280,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),Z6402,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2351 48),Z3514⟩,⟨⟨Z616,Z5585,Z616,Z616⟩,⟨(R u32 Z1627 32),(R (R Z6718 u4 4) u6 6),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2714 113),Z3860⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5852,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1907,(R Z7403 u18 18),Z1907,Z1907⟩,Z2985,Z4766⟩,⟨⟨(R Z1198 u119 119),Z6110,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u10 Z2146 10),Z7617,(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3184,Z5077⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5309,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1488 u25 25),Z6458,(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u48 Z2461 48),Z3614⟩,⟨⟨Z657,Z5700,Z657,Z657⟩,⟨(R u96 Z1652 96),(R (R Z6805 u4 4) u18 18),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2769,Z3879⟩,⟨⟨(R u116 Z1030 116),(R Z5938 u119 119),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1963,(R (R Z7491 u18 18) u34 34),Z1963,Z1963⟩,Z3026,Z4854⟩,⟨⟨(R u96 Z1241 96),Z6248,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2218,Z3236,Z5139⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5197,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u89 Z1337 89),Z6304,(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2275 112),Z3337⟩,⟨⟨(R u65 Z447 65),Z5499,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1534 32),(R Z6586 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R u113 Z2550 113) 116),Z3677⟩,⟨⟨Z748,Z5748,Z748,Z748⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6964 u6 6),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u51 Z2805 51),Z4404⟩,⟨⟨Z1122,(R Z6018 u4 4),Z1122,Z1122⟩,⟨(R u48 Z2038 48),(R Z7544 u18 18),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3105,Z4932⟩⟩,⟨⟨⟨Z276,Z5257,Z276,Z276⟩,⟨(R u89 Z1400 89),(R Z6350 u18 18),(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2314,Z3443⟩,⟨⟨Z548,Z5562,Z548,Z548⟩,⟨(R u32 Z1581 32),Z6680,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u116 Z2671 116),Z3810⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5813,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1863 116),(R (R Z7133 u34 34) u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u113 (R u89 Z2934 89) 113),Z4746⟩,⟨⟨Z1149,(R Z6066 u6 6),Z1149,Z1149⟩,⟨(R u112 Z2076 112),Z7597,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3155,Z5061⟩⟩,⟨⟨⟨Z309,Z5287,Z309,Z309⟩,⟨(R u96 Z1446 96),Z6414,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2362 48),Z3522⟩,⟨⟨Z622,Z5624,Z622,Z622⟩,⟨(R u32 Z1633 32),(R Z6735 u4 4),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2731 u119 119),Z3864⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5858,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1920,(R Z7410 u18 18),Z1920,Z1920⟩,Z2991,Z4782⟩,⟨⟨(R u32 Z1209 32),(R Z6130 u34 34),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2176,(R Z7643 u34 34),Z2176,Z2176⟩,(R Z3207 u110 110),Z5100⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5368,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1499 89),(R Z6478 u119 119),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2468 48),Z3618⟩,⟨⟨Z667,Z5705,Z667,Z667⟩,⟨(R u96 Z1656 96),(R (R Z6819 u4 4) u34 34),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2775,Z3886⟩,⟨⟨Z1044,Z5951,Z1044,Z1044⟩,⟨(R Z1974 u110 110),(R (R Z7497 u18 18) u119 119),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3035,Z4875⟩,⟨⟨(R u96 Z1247 96),Z6262,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2235,(R (R Z3262 u111 111) u119 119),Z5143⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z5217,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1348,Z6318,Z1348,Z1348⟩,(R u112 Z2285 112),Z3392⟩,⟨⟨(R u10 (R u2 Z470 2) 10),Z5505,(R u10 (R u2 Z470 2) 10),(R u10 (R u2 Z470 2) 10)⟩,⟨(R u96 Z1549 96),Z6602,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2554 113),Z3704⟩,⟨⟨Z767,Z5785,Z767,Z767⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z6973 u6 6),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,Z2843,Z4528⟩,⟨⟨Z1129,(R Z6028 u4 4),Z1129,Z1129⟩,⟨(R u48 Z2047 48),(R Z7551 u18 18),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3121,Z5026⟩⟩,⟨⟨⟨Z283,Z5261,Z283,Z283⟩,⟨Z1411,(R Z6368 u18 18),Z1411,Z1411⟩,Z2339,Z3451⟩,⟨⟨(R Z560 u67 67),Z5577,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1602 96),(R Z6694 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u116 (R Z2675 u115 115) 116),Z3827⟩,⟨⟨Z927,Z5831,Z927,Z927⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7318 u18 18),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2946,Z4756⟩,⟨⟨Z1167,(R Z6084 u6 6),Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7602,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3163,Z5065⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5293,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z6424,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2404 48),Z3531⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5652,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z6793 u4 4) u18 18),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2750,Z3871⟩,⟨⟨(R u116 Z1019 116),Z5864,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1927,(R Z7419 u119 119),Z1927,Z1927⟩,Z2996,Z4811⟩,⟨⟨(R u32 Z1218 32),(R Z6156 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z7750 u34 34) u119 119),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3222,Z5110⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5429,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u89 Z1509 89),Z6492,(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2483 112),Z3654⟩,⟨⟨(R u10 Z678 10),Z5720,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6848 u4 4),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2780,Z4124⟩,⟨⟨Z1070,(R Z5966 u4 4),Z1070,Z1070⟩,⟨Z1990,(R (R Z7502 u18 18) u34 34),Z1990,Z1990⟩,(R Z3047 u115 115),Z4894⟩,⟨⟨(R u89 Z1286 89),Z6274,(R u89 Z1286 89),(R u89 Z1286 89)⟩,(R Z2240 u111 111),(R u48 (R u32 Z3283 32) 48),Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5178,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1299 89),Z6284,(R u89 Z1299 89),(R u89 Z1299 89)⟩,(R u48 Z2255 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z392,Z5463,Z392,Z392⟩,⟨(R u32 Z1520 32),(R Z6560 u34 34),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2508 113),Z3663⟩,⟨⟨Z735,Z5738,Z735,Z735⟩,⟨(R Z1760 u66 66),(R Z6855 u4 4),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2786,Z4232⟩,⟨⟨(R Z1090 u81 81),(R (R Z5990 u4 4) u34 34),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2010,(R (R Z7529 u18 18) u34 34),Z2010,Z2010⟩,Z3075,Z4901⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5230,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1383 u25 25),(R Z6334 u119 119),(R Z1383 u25 25),(R Z1383 u25 25)⟩,Z2304,Z3399⟩,⟨⟨Z512,Z5537,Z512,Z512⟩,⟨(R u96 Z1560 96),(R Z6638 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u51 (R u49 Z2586 49) 51),Z3758⟩,⟨⟨Z777,Z5795,Z777,Z777⟩,⟨Z1848,(R Z7093 u18 18),Z1848,Z1848⟩,(R Z2890 u119 119),Z4696⟩,⟨⟨Z1139,(R (R Z6046 u6 6) u18 18),Z1139,Z1139⟩,⟨(R u112 Z2064 112),(R Z7574 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3139,Z5053⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5266,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1426 32),(R (R Z6388 u18 18) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2345 u110 110) u111 111),Z3465⟩,⟨⟨Z600,Z5582,Z600,Z600⟩,⟨(R u96 Z1607 96),Z6710,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u116 Z2680 116),Z3832⟩,⟨⟨Z936,Z5837,Z936,Z936⟩,⟨Z1901,Z7330,Z1901,Z1901⟩,Z2982,Z4762⟩,⟨⟨Z1195,(R Z6100 u6 6),Z1195,Z1195⟩,⟨Z2134,Z7611,Z2134,Z2134⟩,Z3180,Z5070⟩⟩,⟨⟨⟨Z341,Z5306,Z341,Z341⟩,⟨Z1476,Z6442,Z1476,Z1476⟩,(R u48 Z2456 48),Z3589⟩,⟨⟨Z653,Z5686,Z653,Z653⟩,⟨(R u96 Z1649 96),(R (R Z6799 u4 4) u18 18),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2763,Z3876⟩,⟨⟨Z1027,Z5871,Z1027,Z1027⟩,⟨Z1956,Z7460,Z1956,Z1956⟩,Z3009,Z4850⟩,⟨⟨(R u96 Z1235 96),(R Z6240 u18 18),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2205,Z7781,Z2205,Z2205⟩,Z3228,Z5133⟩⟩⟩,⟨⟨⟨⟨Z185,Z5186,Z185,Z185⟩,⟨(R u89 (R Z1306 u81 81) 89),Z6298,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,(R u112 Z2269 112),Z3331⟩,⟨⟨Z405,Z5480,Z405,Z405⟩,⟨(R u32 Z1531 32),Z6570,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2518 113),Z3670⟩,⟨⟨Z739,Z5744,Z739,Z739⟩,⟨Z1765,(R (R Z6950 u6 6) u18 18),Z1765,Z1765⟩,Z2796,Z4344⟩,⟨⟨Z1095,(R Z6012 u4 4),Z1095,Z1095⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z7537 u18 18),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,(R u116 Z3086 116),Z4916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5236,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1397 89),Z6344,(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2311,Z3436⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5555,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z6648,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u51 (R u49 Z2590 49) 51),Z3762⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5809,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1856 116),Z7099,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u113 (R u89 Z2928 89) 113),Z4733⟩,⟨⟨Z1145,(R Z6056 u6 6),Z1145,Z1145⟩,⟨(R u112 Z2071 112),(R (R Z7593 u34 34) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3152,Z5058⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5281,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z6404,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2352 48),Z3515⟩,⟨⟨(R Z617 u74 74),Z5586,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1628 32),(R (R (R Z6721 u4 4) u6 6) u34 34),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2724 113),Z3861⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5855,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1911,(R Z7404 u18 18),Z1911,Z1911⟩,Z2988,Z4767⟩,⟨⟨(R Z1199 u119 119),Z6112,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2164,(R Z7627 u119 119),Z2164,Z2164⟩,Z3189,Z5083⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5310,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1489 u25 25),Z6464,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u48 Z2462 48),Z3615⟩,⟨⟨Z664,Z5701,Z664,Z664⟩,⟨(R u96 Z1653 96),(R (R Z6808 u4 4) u34 34),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2771,Z3880⟩,⟨⟨(R u116 Z1031 116),Z5943,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1969,(R Z7492 u18 18),Z1969,Z1969⟩,Z3028,Z4857⟩,⟨⟨(R u96 Z1242 96),(R Z6254 u34 34),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2229,Z3250,Z5140⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5203,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 Z1338 89),(R Z6310 u34 34),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2279 112),Z3339⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5501,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1535 32),(R Z6588 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R u113 Z2551 113) 116),Z3679⟩,⟨⟨Z749,Z5749,Z749,Z749⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6967 u6 6) u119 119),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2807,Z4484⟩,⟨⟨Z1126,(R Z6020 u4 4),Z1126,Z1126⟩,⟨(R u48 Z2039 48),(R Z7545 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3108,Z4971⟩⟩,⟨⟨⟨Z277,Z5258,Z277,Z277⟩,⟨(R u89 Z1401 89),(R Z6352 u18 18),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2315,Z3446⟩,⟨⟨Z551,Z5563,Z551,Z551⟩,⟨(R u32 Z1582 32),Z6684,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u116 Z2672 116),Z3823⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5814,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,(R Z7307 u18 18),Z1866,Z1866⟩,(R u113 Z2936 113),Z4751⟩,⟨⟨Z1160,(R Z6070 u6 6),Z1160,Z1160⟩,⟨Z2083,Z7598,Z2083,Z2083⟩,Z3156,Z5062⟩⟩,⟨⟨⟨Z310,Z5288,Z310,Z310⟩,⟨(R u96 Z1450 96),Z6416,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2364 48),Z3524⟩,⟨⟨Z628,Z5645,Z628,Z628⟩,⟨(R u32 Z1636 32),(R Z6766 u4 4),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2734,Z3866⟩,⟨⟨(R (R (R Z1015 u4 4) u18 18) u52 52),Z5859,(R (R (R Z1015 u4 4) u18 18) u52 52),(R (R (R Z1015 u4 4) u18 18) u52 52)⟩,⟨Z1922,Z7414,Z1922,Z1922⟩,Z2993,Z4783⟩,⟨⟨(R u32 Z1210 32),Z6134,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z7648 u34 34) u119 119),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R Z3208 u110 110),Z5101⟩⟩,⟨⟨⟨Z353,Z5417,Z353,Z353⟩,⟨(R u89 Z1503 89),(R Z6480 u119 119),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u48 Z2471 48),Z3619⟩,⟨⟨Z668,Z5706,Z668,Z668⟩,⟨(R u96 Z1657 96),(R Z6820 u4 4),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2776,Z4032⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z5954 u4 4) u6 6),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1976 u110 110),(R Z7498 u18 18),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3037,Z4878⟩,⟨⟨(R u89 Z1281 89),Z6264,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2236 u111 111),Z3264,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5218,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,Z6320,Z1351,Z1351⟩,(R u112 Z2286 112),Z3393⟩,⟨⟨(R u10 Z471 10),Z5506,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1556 96),(R Z6614 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2555 113),Z3706⟩,⟨⟨(R Z772 u111 111),Z5788,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1844 u4 4) u34 34) u52 52),(R (R Z6992 u6 6) u34 34),(R (R (R Z1844 u4 4) u34 34) u52 52),(R (R (R Z1844 u4 4) u34 34) u52 52)⟩,Z2844,Z4536⟩,⟨⟨Z1131,(R Z6032 u6 6),Z1131,Z1131⟩,⟨(R u48 Z2048 48),(R (R Z7562 u18 18) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3130 u53 53) u57 57),Z5028⟩⟩,⟨⟨⟨Z287,Z5262,Z287,Z287⟩,⟨(R u32 Z1418 32),(R Z6372 u18 18),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2340,Z3452⟩,⟨⟨(R Z563 u67 67),Z5578,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1603 96),(R Z6696 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 (R Z2676 u115 115) 116),Z3828⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5832,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7319 u18 18),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2958,Z4757⟩,⟨⟨Z1177,(R (R Z6088 u6 6) u119 119),Z1177,Z1177⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7603,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3165,Z5066⟩⟩,⟨⟨⟨Z329,Z5298,Z329,Z329⟩,⟨(R u96 Z1457 96),Z6432,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2405 48),Z3533⟩,⟨⟨Z645,Z5658,Z645,Z645⟩,⟨(R u96 Z1645 96),(R (R Z6794 u4 4) u18 18),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2754,Z3872⟩,⟨⟨Z1021,Z5865,Z1021,Z1021⟩,⟨Z1932,Z7422,Z1932,Z1932⟩,Z2998,Z4821⟩,⟨⟨(R u32 Z1219 32),Z6168,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,(R (R Z7764 u34 34) u119 119),Z2189,Z2189⟩,Z3223,Z5114⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5430,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u89 Z1510 89),(R Z6544 u34 34),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2484 112),Z3656⟩,⟨⟨(R Z695 u6 6),Z5723,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6851 u4 4),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2781,Z4148⟩,⟨⟨Z1076,(R Z5968 u4 4),Z1076,Z1076⟩,⟨Z1993,(R (R Z7522 u18 18) u34 34),Z1993,Z1993⟩,(R Z3049 u115 115),Z4896⟩,⟨⟨(R u89 Z1290 89),Z6276,(R u89 Z1290 89),(R u89 Z1290 89)⟩,(R Z2241 u111 111),(R u48 (R u32 Z3284 32) 48),Z5160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5183,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6288,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u48 Z2259 48),Z3318⟩,⟨⟨Z401,Z5473,Z401,Z401⟩,⟨(R u32 Z1521 32),(R Z6564 u34 34),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u113 Z2509 113),Z3665⟩,⟨⟨Z736,Z5741,Z736,Z736⟩,⟨(R Z1761 u66 66),(R Z6919 u6 6),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u51 Z2792 51),Z4236⟩,⟨⟨(R Z1091 u81 81),(R (R Z5992 u4 4) u34 34),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2016,(R (R Z7530 u18 18) u34 34),Z2016,Z2016⟩,(R Z3077 u52 52),Z4903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5231,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,(R Z6336 u119 119),Z1385,Z1385⟩,Z2305,Z3424⟩,⟨⟨Z518,Z5540,Z518,Z518⟩,⟨(R u32 Z1573 32),(R Z6640 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u51 (R u49 Z2587 49) 51),Z3759⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5801,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1850 116),(R Z7094 u18 18),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u113 Z2921 113),Z4708⟩,⟨⟨Z1140,(R (R Z6048 u6 6) u18 18),Z1140,Z1140⟩,⟨(R u112 Z2065 112),(R Z7588 u34 34),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3140,Z5054⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5267,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1430 32),(R Z6392 u18 18),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2349 48),Z3508⟩,⟨⟨(R Z612 u74 74),Z5583,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1608 96),Z6712,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2712 113),Z3854⟩,⟨⟨Z941,Z5845,Z941,Z941⟩,⟨Z1905,(R Z7398 u18 18),Z1905,Z1905⟩,Z2983,Z4763⟩,⟨⟨(R Z1196 u119 119),Z6106,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2135,(R Z7614 u119 119),Z2135,Z2135⟩,Z3181,Z5071⟩⟩,⟨⟨⟨Z342,Z5307,Z342,Z342⟩,⟨Z1480,Z6444,Z1480,Z1480⟩,(R u48 Z2457 48),Z3596⟩,⟨⟨Z654,Z5692,Z654,Z654⟩,⟨(R u96 Z1650 96),(R (R (R Z6802 u4 4) u18 18) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2764,Z3877⟩,⟨⟨(R u116 Z1028 116),Z5872,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1957,(R Z7464 u119 119),Z1957,Z1957⟩,(R u51 Z3017 51),Z4851⟩,⟨⟨(R u96 Z1236 96),Z6244,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R Z7792 u119 119),Z2209,Z2209⟩,Z3234,Z5137⟩⟩⟩,⟨⟨⟨⟨Z186,Z5189,Z186,Z186⟩,⟨(R (R Z1329 u18 18) u25 25),Z6300,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,(R u112 Z2273 112),Z3333⟩,⟨⟨(R u65 Z443 65),Z5484,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1532 32),Z6576,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3672⟩,⟨⟨Z740,Z5745,Z740,Z740⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R (R Z6955 u6 6) u18 18) u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2797,Z4392⟩,⟨⟨(R Z1119 u6 6),(R (R Z6014 u4 4) u119 119),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7539 u18 18),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,(R u116 Z3087 116),Z4923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5242,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1398 89),Z6346,(R u89 Z1398 89),(R u89 Z1398 89)⟩,Z2312,Z3437⟩,⟨⟨Z541,Z5558,Z541,Z541⟩,⟨(R u32 Z1577 32),Z6652,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3763⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5810,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1858 116),(R Z7103 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u113 Z2930 113),Z4740⟩,⟨⟨Z1147,(R (R Z6062 u6 6) u34 34),Z1147,Z1147⟩,⟨(R u112 Z2073 112),(R Z7594 u34 34),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3153,Z5059⟩⟩,⟨⟨⟨Z300,Z5282,Z300,Z300⟩,⟨(R u96 Z1444 96),(R Z6410 u34 34),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2360 48),Z3517⟩,⟨⟨Z618,Z5597,Z618,Z618⟩,⟨(R u32 Z1629 32),(R (R Z6722 u4 4) u6 6),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2725 113),Z3862⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5856,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1917,(R (R Z7407 u18 18) u119 119),Z1917,Z1917⟩,Z2989,Z4773⟩,⟨⟨(R Z1200 u119 119),Z6118,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2165,(R Z7628 u119 119),Z2165,Z2165⟩,Z3191,Z5091⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5312,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1497 89),Z6468,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u48 Z2466 48),Z3616⟩,⟨⟨Z665,Z5702,Z665,Z665⟩,⟨(R u96 Z1654 96),(R Z6809 u4 4),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2773,Z3881⟩,⟨⟨Z1036,Z5946,Z1036,Z1036⟩,⟨(R Z1971 u110 110),(R Z7493 u18 18),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3031,Z4858⟩,⟨⟨(R u96 Z1244 96),(R Z6256 u34 34),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2230,(R Z3260 u111 111),Z5141⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5211,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 Z1340 89),Z6314,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2280 112),Z3341⟩,⟨⟨(R u65 Z450 65),Z5502,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1546 96),Z6594,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 (R u113 Z2552 113) 116),Z3701⟩,⟨⟨Z761,Z5750,Z761,Z761⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6969 u6 6),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z2811 u53 53),Z4492⟩,⟨⟨Z1127,(R Z6022 u4 4),Z1127,Z1127⟩,⟨(R u48 Z2044 48),(R (R Z7548 u18 18) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3109,Z5001⟩⟩,⟨⟨⟨Z281,Z5259,Z281,Z281⟩,⟨(R u89 Z1402 89),(R (R Z6362 u18 18) u34 34),(R u89 Z1402 89),(R u89 Z1402 89)⟩,Z2318,Z3447⟩,⟨⟨Z557,Z5564,Z557,Z557⟩,⟨(R u96 Z1599 96),Z6686,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u116 Z2673 116),Z3824⟩,⟨⟨Z920,Z5815,Z920,Z920⟩,⟨Z1871,(R (R Z7310 u18 18) u34 34),Z1871,Z1871⟩,(R u113 (R u89 Z2937 89) 113),Z4753⟩,⟨⟨Z1161,(R Z6072 u6 6),Z1161,Z1161⟩,⟨Z2084,Z7600,Z2084,Z2084⟩,Z3157,Z5063⟩⟩,⟨⟨⟨Z320,Z5290,Z320,Z320⟩,⟨(R u96 Z1451 96),Z6418,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2402 48),Z3525⟩,⟨⟨Z634,Z5649,Z634,Z634⟩,⟨(R u32 Z1640 32),(R (R Z6779 u4 4) u18 18),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2748,Z3868⟩,⟨⟨Z1017,Z5860,Z1017,Z1017⟩,⟨Z1923,Z7415,Z1923,Z1923⟩,Z2994,Z4802⟩,⟨⟨(R u32 Z1215 32),Z6152,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2185 u74 74) u110 110),Z7658,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,(R Z3210 u110 110),Z5104⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5423,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u89 Z1504 89),Z6484,(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2481 112),Z3620⟩,⟨⟨Z671,Z5707,Z671,Z671⟩,⟨(R u96 Z1658 96),(R (R (R Z6844 u4 4) u34 34) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2777,Z4096⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z5956 u4 4) u6 6),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1977,(R Z7499 u18 18),Z1977,Z1977⟩,Z3044,Z4879⟩,⟨⟨(R u89 Z1283 89),Z6266,(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R Z2237 u111 111),(R u48 (R u32 Z3274 32) 48),Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z5221,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1359 u74 74),Z6322,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2287 112),Z3394⟩,⟨⟨(R u10 Z472 10),Z5508,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1557 96),(R Z6616 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨(R Z773 u111 111),Z5792,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1845,(R (R Z7005 u6 6) u119 119),Z1845,Z1845⟩,Z2864,Z4620⟩,⟨⟨Z1133,(R Z6038 u6 6),Z1133,Z1133⟩,⟨(R u48 Z2050 48),(R Z7566 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3131 u53 53) u57 57),Z5049⟩⟩,⟨⟨⟨Z288,Z5263,Z288,Z288⟩,⟨(R u32 Z1419 32),(R Z6376 u18 18),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R Z2342 u110 110) u111 111),Z3455⟩,⟨⟨(R Z564 u67 67),Z5579,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1604 96),(R Z6698 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u116 (R Z2677 u115 115) 116),Z3829⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5833,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7323,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2959,Z4759⟩,⟨⟨Z1180,(R Z6092 u6 6),Z1180,Z1180⟩,⟨Z2110,Z7604,Z2110,Z2110⟩,Z3175,Z5067⟩⟩,⟨⟨⟨Z330,Z5303,Z330,Z330⟩,⟨(R u96 Z1458 96),(R Z6434 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2407 48),Z3534⟩,⟨⟨Z650,Z5661,Z650,Z650⟩,⟨(R u96 Z1646 96),(R (R (R Z6796 u4 4) u18 18) u34 34),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2755 u50 50) u53 53),Z3873⟩,⟨⟨(R u116 Z1022 116),Z5868,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1948 u6 6),(R Z7445 u34 34),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2999,Z4827⟩,⟨⟨(R u32 Z1221 32),Z6234,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,Z7769,Z2193,Z2193⟩,Z3224,Z5116⟩⟩,⟨⟨⟨Z380,Z5453,Z380,Z380⟩,⟨(R u89 Z1511 89),(R Z6552 u34 34),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2485 112),Z3658⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5724,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6852 u4 4) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2782,Z4164⟩,⟨⟨Z1077,(R Z5970 u4 4),Z1077,Z1077⟩,⟨Z1996,(R (R Z7523 u18 18) u34 34),Z1996,Z1996⟩,(R Z3050 u115 115),Z4897⟩,⟨⟨(R u89 Z1292 89),(R Z6278 u119 119),(R u89 Z1292 89),(R u89 Z1292 89)⟩,(R u48 Z2248 48),(R u112 (R u96 Z3300 96) 112),Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z5184,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z6290,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,(R u48 Z2260 48),Z3322⟩,⟨⟨Z403,Z5476,Z403,Z403⟩,⟨(R u32 Z1522 32),(R Z6566 u34 34),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u113 Z2515 113),Z3666⟩,⟨⟨Z737,Z5742,Z737,Z737⟩,⟨(R Z1762 u66 66),(R (R Z6946 u6 6) u18 18),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u51 Z2794 51),Z4240⟩,⟨⟨(R Z1093 u81 81),(R Z5994 u4 4),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7531 u18 18),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R Z3078 u52 52),Z4904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5233,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1388 89),Z6338,(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2308,Z3433⟩,⟨⟨Z519,Z5541,Z519,Z519⟩,⟨(R u32 Z1574 32),Z6644,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u51 (R u49 Z2588 49) 51),Z3760⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5804,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1852 116),(R Z7097 u34 34),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2924 113),Z4720⟩,⟨⟨Z1142,(R Z6050 u6 6),Z1142,Z1142⟩,⟨(R u112 Z2067 112),(R Z7589 u34 34),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3146,Z5056⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5272,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),(R Z6396 u18 18),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2350 48),Z3510⟩,⟨⟨(R Z614 u74 74),Z5584,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1624,(R (R (R Z6717 u4 4) u6 6) u18 18),Z1624,Z1624⟩,(R u113 Z2713 113),Z3859⟩,⟨⟨Z967,Z5849,Z967,Z967⟩,⟨Z1906,(R (R Z7401 u18 18) u34 34),Z1906,Z1906⟩,Z2984,Z4764⟩,⟨⟨(R Z1197 u119 119),Z6108,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2136,Z7616,Z2136,Z2136⟩,Z3182,Z5072⟩⟩,⟨⟨⟨Z346,Z5308,Z346,Z346⟩,⟨Z1486,(R Z6454 u34 34),Z1486,Z1486⟩,(R u48 Z2458 48),Z3613⟩,⟨⟨Z656,Z5697,Z656,Z656⟩,⟨(R u96 Z1651 96),(R (R Z6804 u4 4) u18 18),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2768,Z3878⟩,⟨⟨Z1029,Z5895,Z1029,Z1029⟩,⟨Z1960,(R Z7489 u18 18),Z1960,Z1960⟩,Z3018,Z4852⟩,⟨⟨(R u96 Z1238 96),Z6246,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,(R Z7828 u119 119),Z2217,Z2217⟩,Z3235,Z5138⟩⟩⟩,⟨⟨⟨⟨Z187,Z5192,Z187,Z187⟩,⟨(R u89 Z1335 89),Z6302,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2274 112),Z3335⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5487,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1533 32),Z6584,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R u113 Z2549 113) 116),Z3675⟩,⟨⟨Z747,Z5746,Z747,Z747⟩,⟨Z1796,(R Z6962 u6 6),Z1796,Z1796⟩,(R u51 Z2804 51),Z4396⟩,⟨⟨(R (R Z1121 u6 6) u18 18),(R (R Z6016 u4 4) u119 119),(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7542 u18 18) u119 119),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3101,Z4926⟩⟩,⟨⟨⟨Z244,Z5253,Z244,Z244⟩,⟨(R u89 Z1399 89),Z6348,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2313,Z3439⟩,⟨⟨Z542,Z5561,Z542,Z542⟩,⟨(R u32 Z1578 32),(R Z6676 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u116 Z2668 116),Z3764⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5811,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1860 116),(R Z7108 u34 34),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u113 Z2933 113),Z4743⟩,⟨⟨Z1148,(R (R Z6064 u6 6) u34 34),Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R Z7596 u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3154,Z5060⟩⟩,⟨⟨⟨Z308,Z5284,Z308,Z308⟩,⟨(R u96 Z1445 96),(R Z6412 u34 34),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2361 48),Z3521⟩,⟨⟨Z621,Z5603,Z621,Z621⟩,⟨(R u32 Z1632 32),(R (R (R Z6727 u4 4) u6 6) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u113 Z2726 113),Z3863⟩,⟨⟨(R (R (R Z1012 u4 4) u18 18) u52 52),Z5857,(R (R (R Z1012 u4 4) u18 18) u52 52),(R (R (R Z1012 u4 4) u18 18) u52 52)⟩,⟨Z1919,(R Z7409 u18 18),Z1919,Z1919⟩,Z2990,Z4779⟩,⟨⟨(R u32 Z1206 32),Z6120,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2170,(R Z7629 u119 119),Z2170,Z2170⟩,Z3193,Z5097⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5362,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1498 89),Z6476,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u48 Z2467 48),Z3617⟩,⟨⟨Z666,Z5704,Z666,Z666⟩,⟨(R u96 Z1655 96),(R (R Z6814 u4 4) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2774,Z3885⟩,⟨⟨Z1042,Z5950,Z1042,Z1042⟩,⟨(R Z1972 u110 110),(R Z7494 u18 18),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3032,Z4871⟩,⟨⟨(R u96 Z1245 96),Z6260,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2231,(R (R Z3261 u111 111) u119 119),Z5142⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5213,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u89 Z1342 89),Z6316,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2281 112),Z3384⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5503,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1547 96),Z6596,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2553 113),Z3703⟩,⟨⟨Z764,Z5760,Z764,Z764⟩,⟨Z1818,(R Z6970 u6 6),Z1818,Z1818⟩,Z2840,Z4512⟩,⟨⟨Z1128,(R Z6026 u4 4),Z1128,Z1128⟩,⟨(R u48 Z2045 48),(R Z7550 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3115,Z5007⟩⟩,⟨⟨⟨Z282,Z5260,Z282,Z282⟩,⟨Z1405,(R (R Z6364 u18 18) u34 34),Z1405,Z1405⟩,Z2319,Z3449⟩,⟨⟨(R Z559 u67 67),Z5565,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1600 96),(R Z6692 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u116 Z2674 116),Z3825⟩,⟨⟨Z922,Z5816,Z922,Z922⟩,⟨Z1873,(R Z7312 u18 18),Z1873,Z1873⟩,(R u113 (R u89 Z2939 89) 113),Z4755⟩,⟨⟨Z1164,(R Z6076 u6 6),Z1164,Z1164⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7601 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3158,Z5064⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5291,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z6420,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2403 48),Z3528⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5650,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6784 u4 4),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z3869⟩,⟨⟨Z1018,Z5862,Z1018,Z1018⟩,⟨Z1924,Z7416,Z1924,Z1924⟩,Z2995,Z4808⟩,⟨⟨(R u32 Z1216 32),(R Z6154 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7737 u34 34) u119 119),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3211,Z5107⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5427,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u89 Z1505 89),Z6488,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2482 112),Z3644⟩,⟨⟨(R u10 Z677 10),Z5712,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6846 u4 4) u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2778,Z4100⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z5958 u4 4),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1989,(R Z7500 u18 18),Z1989,Z1989⟩,(R Z3046 u115 115),Z4884⟩,⟨⟨(R u89 Z1284 89),Z6268,(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R Z2238 u111 111),(R u48 (R u32 Z3280 32) 48),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z226 65),Z5224,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z6324,Z1360,Z1360⟩,Z2295,Z3395⟩,⟨⟨(R u10 Z475 10),Z5516,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1558 96),Z6626,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2557 113),Z3741⟩,⟨⟨(R Z774 u111 111),Z5793,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1846,(R Z7082 u18 18),Z1846,Z1846⟩,(R Z2865 u52 52),Z4628⟩,⟨⟨Z1134,(R Z6042 u6 6),Z1134,Z1134⟩,⟨(R u112 Z2058 112),(R Z7568 u34 34),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3132,Z5050⟩⟩,⟨⟨⟨Z289,Z5264,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z6384 u18 18),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R (R Z2343 u110 110) u111 111),Z3456⟩,⟨⟨(R u10 Z569 10),Z5580,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1605 96),(R Z6700 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u116 (R Z2678 u115 115) 116),Z3830⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5834,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1899,Z7325,Z1899,Z1899⟩,Z2962,Z4760⟩,⟨⟨Z1186,(R Z6096 u6 6),Z1186,Z1186⟩,⟨Z2113,Z7605,Z2113,Z2113⟩,Z3176,Z5068⟩⟩,⟨⟨⟨Z335,Z5304,Z335,Z335⟩,⟨Z1466,(R Z6436 u119 119),Z1466,Z1466⟩,(R u48 Z2408 48),Z3564⟩,⟨⟨Z651,Z5671,Z651,Z651⟩,⟨(R u96 Z1647 96),(R (R Z6797 u4 4) u18 18),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2759 u50 50) u53 53),Z3874⟩,⟨⟨(R u116 Z1024 116),Z5869,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1950 u6 6) u34 34),Z7453,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,(R u51 Z3004 51),Z4833⟩,⟨⟨(R u96 Z1229 96),Z6236,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,Z7775,Z2203,Z2203⟩,Z3225,Z5122⟩⟩,⟨⟨⟨Z386,Z5459,Z386,Z386⟩,⟨Z1512,(R (R Z6554 u34 34) u119 119),Z1512,Z1512⟩,(R u112 (R (R Z2487 u110 110) u111 111) 112),Z3660⟩,⟨⟨(R Z721 u110 110),Z5727,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1749,(R Z6853 u4 4),Z1749,Z1749⟩,Z2783,Z4172⟩,⟨⟨Z1082,(R (R Z5974 u4 4) u18 18),Z1082,Z1082⟩,⟨Z2004,(R (R Z7524 u18 18) u34 34),Z2004,Z2004⟩,(R Z3051 u115 115),Z4898⟩,⟨⟨(R u89 Z1293 89),(R Z6280 u119 119),(R u89 Z1293 89),(R u89 Z1293 89)⟩,(R u48 Z2249 48),(R u112 (R u96 Z3306 96) 112),Z5167⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21117 ok21117)
