import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s10378 : Store4 := (node (node (node (node (node (lf 1122313) (lf 136905775308983) (lf 107756703334436) (lf 1122313)) (node (lf 31338833174565) (lf 3244363) (lf 108859839103046) (lf 31338833174565)) (node (lf 4094074909) (lf 74772293795848) (lf 4094074909) (lf 4094074909)) (node (lf 121510330671253) (lf 747675606824828942) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 9346855575561) (lf 3350935) (lf 7248166954) (lf 9346855575561)) (node (lf 24741897609229) (lf 3309933) (lf 135247849947218) (lf 24741897609229)) (node (lf 1468229558850879559) (lf 9002902895471056437256) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 14832804045) (lf 78073513525262) (lf 14832804045) (lf 14832804045))) (node (node (lf 116558702772373) (lf 3309861) (lf 107760327360562) (lf 116558702772373)) (node (lf 11879653521) (lf 8855211853688846254096) (lf 11879653521) (lf 11879653521)) (node (lf 128106595131529) (lf 76969169682444) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 91262820859926) (lf 7986798663) (lf 7986798663))) (node (node (lf 29140078370853) (lf 3359035) (lf 127550597431346) (lf 29140078370853)) (node (lf 64325524299813) (lf 5503336481) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448519) (lf 891789700221157388) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 108857154650134) (lf 13577380161131920359472) (lf 13577380161131920359472)))) (node (node (node (lf 1171597) (lf 13946306041455445950554) (lf 5503533092) (lf 1171597)) (node (lf 31338833158153) (lf 3539285) (lf 108859839316038) (lf 31338833158153)) (node (lf 12819292319) (lf 747672310437429256) (lf 12819292319) (lf 12819292319)) (node (lf 135254830153943) (lf 78070292037646) (lf 135254830153943) (lf 135254830153943))) (node (node (lf 188437) (lf 3178765) (lf 1044943972181000234) (lf 188437)) (node (lf 11812577420) (lf 3482023) (lf 127551536988264) (lf 11812577420)) (node (lf 14362935495) (lf 74774039117832) (lf 14362935495) (lf 14362935495)) (node (lf 14967038159) (lf 81367216078868) (lf 14967038159) (lf 14967038159))) (node (node (lf 3959660571) (lf 3326247) (lf 108858899480626) (lf 3959660571)) (node (lf 63225610018867) (lf 76974471397388) (lf 63225610018867) (lf 63225610018867)) (node (lf 181425459019851) (lf 76969169731596) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129454243913) (lf 5503270934) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1315079681447624741) (lf 3440961) (lf 134148606820402) (lf 1315079681447624741)) (node (lf 65424633258023) (lf 5239505895649074839560) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 76973062373388) (lf 7583965201) (lf 7583965201)) (node (lf 8255365235) (lf 7248363542) (lf 8255365235) (lf 8255365235)))) (node (node (node (lf 1207006484530069517) (lf 140754468700348) (lf 8187953188) (lf 1207006484530069517)) (node (lf 1044931881915957384) (lf 3162467) (lf 8187953226) (lf 1044931881915957384)) (node (lf 178125984563269) (lf 891787497708077064) (lf 178125984563269) (lf 178125984563269)) (node (lf 14564270233) (lf 891790798793261070) (lf 14564270233) (lf 14564270233))) (node (node (lf 221207) (lf 3293455) (lf 7248429098) (lf 221207)) (node (lf 34637770743847) (lf 3449251) (lf 34637770743847) (lf 34637770743847)) (node (lf 48933166964805) (lf 639588120148426764) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 81372048146452) (lf 1827025) (lf 1827025))) (node (node (lf 85837127663781805736280084) (lf 3244331) (lf 127550328750130) (lf 85837127663781805736280084)) (node (lf 7717969971) (lf 10804936726) (lf 7717969971) (lf 7717969971)) (node (lf 42336231399437) (lf 1098955282677317644) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549880520) (lf 4966465558) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1324114368627277863) (lf 3178821) (lf 1044943972181033030) (lf 1324114368627277863)) (node (lf 67624059232299) (lf 630578720125583368) (lf 67624059232299) (lf 67624059232299)) (node (lf 14027432081) (lf 76974002110476) (lf 14027432081) (lf 14027432081)) (node (lf 8255332403) (lf 8187953174) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 1216014783430770703) (lf 2105597) (lf 107756703334442) (lf 1216014783430770703)) (node (lf 163831125213227) (lf 3342691) (lf 127550597431378) (lf 163831125213227)) (node (lf 14228717765) (lf 74774038855688) (lf 14228717765) (lf 14228717765)) (node (lf 14899970267) (lf 1098956382189207566) (lf 14899970267) (lf 14899970267))) (node (node (lf 679963) (lf 3522845) (lf 127550597431338) (lf 679963)) (node (lf 7583703087) (lf 3277179) (lf 7583703087) (lf 7583703087)) (node (lf 128106595147973) (lf 76971317051404) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757471846) (lf 84667898478614) (lf 23757471846) (lf 23757471846))) (node (node (lf 270353) (lf 3326259) (lf 7248429106) (lf 270353)) (node (lf 33538661834789) (lf 17247649814) (lf 33538661834789) (lf 33538661834789)) (node (lf 120960037978252) (lf 1044912086343630860) (lf 120960037978252) (lf 120960037978252)) (node (lf 1639378441600868396) (lf 134148203626518) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 12215189671) (lf 3211591) (lf 1044943972181098566) (lf 12215189671)) (node (lf 67623924883483) (lf 9002650693891923230728) (lf 67623924883483) (lf 67623924883483)) (node (lf 1744981) (lf 78073513033742) (lf 1744981) (lf 1744981)) (node (lf 138555110105300) (lf 84667898675226) (lf 138555110105300) (lf 138555110105300))))) (node (node (node (node (lf 1188989886728896521) (lf 2039929) (lf 5503336484) (lf 1188989886728896521)) (node (lf 22542605918217) (lf 3293515) (lf 1044943972449714246) (lf 22542605918217)) (node (lf 16980091061) (lf 74774038626312) (lf 16980091061) (lf 16980091061)) (node (lf 134704470204565) (lf 78068681359374) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 8187691050) (lf 82209907429036952849072136)) (node (lf 59926403964965) (lf 3285391) (lf 8188166226) (lf 59926403964965)) (node (lf 1468229559387750471) (lf 891787501197901832) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16980353229) (lf 1044913187063660558) (lf 16980353229) (lf 16980353229))) (node (node (lf 116560313417877) (lf 3326245) (lf 108856617779250) (lf 116560313417877)) (node (lf 16174686377) (lf 7822194198753371848744) (lf 16174686377) (lf 16174686377)) (node (lf 8560262142083443769480) (lf 76970780295180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 91264968343574) (lf 7986798631) (lf 7986798631))) (node (node (lf 160531650773029) (lf 3350935) (lf 1099005860212703282) (lf 160531650773029)) (node (lf 93091568025198314593337364) (lf 10805198898) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13893165199) (lf 76971317477388) (lf 13893165199) (lf 13893165199)) (node (lf 8255348851) (lf 1098987168514752534) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 1269901) (lf 13946297033705831219258) (lf 127550328815652) (lf 1269901)) (node (lf 57727112224777) (lf 3318163) (lf 1107994368172539974) (lf 57727112224777)) (node (lf 96718788214909369626001440) (lf 74772293959688) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 5973385289) (lf 78070828908558) (lf 5973385289) (lf 5973385289))) (node (node (lf 221205) (lf 3293453) (lf 108859839004714) (lf 221205)) (node (lf 12617883788) (lf 3506545) (lf 134148606820460) (lf 12617883788)) (node (lf 14362984647) (lf 1098953083654389768) (lf 14362984647) (lf 14362984647)) (node (lf 14967038111) (lf 81369363562516) (lf 14967038111) (lf 14967038111))) (node (node (lf 3959676955) (lf 3424553) (lf 1107994367903711282) (lf 3959676955)) (node (lf 3959857203) (lf 81367216168980) (lf 3959857203) (lf 3959857203)) (node (lf 1679437) (lf 76970780344332) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 127550328487958) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1368103) (lf 3473729) (lf 135248118464562) (lf 1368103)) (node (lf 3825655849) (lf 630578716099051528) (lf 3825655849) (lf 3825655849)) (node (lf 14027448525) (lf 1107962482066604044) (lf 14027448525) (lf 14027448525)) (node (lf 7986896979) (lf 127550328815638) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1207006484530167821) (lf 1056895) (lf 882796790993535014) (lf 1207006484530167821)) (node (lf 1044936279962468488) (lf 3195235) (lf 127550597431370) (lf 1044936279962468488)) (node (lf 178126521434181) (lf 74771757154312) (lf 178126521434181) (lf 178126521434181)) (node (lf 67626072694859) (lf 9002902898769591320590) (lf 67626072694859) (lf 67626072694859))) (node (node (lf 417815) (lf 3457297) (lf 134148203888682) (lf 417815)) (node (lf 25841409253391) (lf 3187075) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 666609714020384780) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810641) (lf 81371108884500) (lf 1810641) (lf 1810641))) (node (node (lf 86322065875085) (lf 3260715) (lf 7248363570) (lf 86322065875085)) (node (lf 7718002739) (lf 17247387670) (lf 7718002739) (lf 7718002739)) (node (lf 59928551710733) (lf 882782497342373900) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957033337000) (lf 5503336470) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1324114369164148775) (lf 3227973) (lf 1098987168514785350) (lf 1324114369164148775)) (node (lf 67624193450027) (lf 639585917232857096) (lf 67624193450027) (lf 67624193450027)) (node (lf 7718215763) (lf 78068681195534) (lf 7718215763) (lf 7718215763)) (node (lf 7718199347) (lf 127551536955414) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 11745239183) (lf 3219847) (lf 4966465578) (lf 11745239183)) (node (lf 163831125229611) (lf 3178857) (lf 1099005860212703314) (lf 163831125229611)) (node (lf 14228750533) (lf 1098953083654127624) (lf 14228750533) (lf 14228750533)) (node (lf 6241869909) (lf 78073513459726) (lf 6241869909) (lf 6241869909))) (node (node (lf 679987) (lf 3178789) (lf 134148204101674) (lf 679987)) (node (lf 7583703057) (lf 3416479) (lf 7583703057) (lf 7583703057)) (node (lf 110514274869385) (lf 76973061881868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 1044919782924828694) (lf 7986815079) (lf 7986815079))) (node (node (lf 1319071) (lf 3375413) (lf 134148203888690) (lf 1319071)) (node (lf 29140480991253) (lf 91262820859937) (lf 29140480991253) (lf 29140480991253)) (node (lf 1695823) (lf 76973062111244) (lf 1695823) (lf 1695823)) (node (lf 1639371844329504812) (lf 135247849472022) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 12215238823) (lf 3293511) (lf 108858899578950) (lf 12215238823)) (node (lf 94905178124558541550665754) (lf 639585922064695304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 64327135158341) (lf 693632411296284686) (lf 64327135158341) (lf 64327135158341)) (node (lf 138555110105268) (lf 84670583029786) (lf 138555110105268) (lf 138555110105268))))) (node (node (node (node (lf 110512261177481) (lf 136905775554793) (lf 127550328553508) (lf 110512261177481)) (node (lf 57727112241189) (lf 3342667) (lf 9003056051943247773766) (lf 57727112241189)) (node (lf 4228341815) (lf 74774978150408) (lf 4228341815) (lf 4228341815)) (node (lf 65426781003847) (lf 882783596854001678) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 6493974569610265067656) (lf 3547567) (lf 108856617779242) (lf 6493974569610265067656)) (node (lf 59926403964941) (lf 3375473) (lf 134148606820434) (lf 59926403964941)) (node (lf 1468229559387799623) (lf 74772294221832) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 14832738461) (lf 78073513738254) (lf 14832738461) (lf 14832738461))) (node (node (lf 972878685320454280) (lf 3162407) (lf 108857154650162) (lf 972878685320454280)) (node (lf 32439284441139) (lf 639585916092006408) (lf 32439284441139) (lf 32439284441139)) (node (lf 181424653697099) (lf 76971317166092) (lf 181424653697099) (lf 181424653697099)) (node (lf 6912794663) (lf 3355787286) (lf 6912794663) (lf 6912794663))) (node (node (lf 160532187643941) (lf 3375425) (lf 127551536955442) (lf 160532187643941)) (node (lf 134702591025301) (lf 8657715250) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 76973062307852) (lf 1712209) (lf 1712209)) (node (lf 7852679251) (lf 108859839004694) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1269903) (lf 2072701) (lf 7248429092) (lf 1269903)) (node (lf 89464347826477860678582280) (lf 3514795) (lf 127550328815690) (lf 89464347826477860678582280)) (node (lf 1548465) (lf 1044909887320309768) (lf 1548465) (lf 1548465)) (node (lf 14564384981) (lf 1044913185855258638) (lf 14564384981) (lf 14564384981))) (node (node (lf 417813) (lf 3326221) (lf 5503533098) (lf 417813)) (node (lf 1433647) (lf 3178869) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 74774978641928) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 81368826920980) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 6107160603) (lf 3162411) (lf 108859839004722) (lf 6107160603)) (node (lf 7717953587) (lf 81372517908500) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162635) (lf 76971317215244) (lf 59928820162635) (lf 59928820162635)) (node (lf 57731273269289) (lf 107756703334422) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 56628003282983) (lf 3522881) (lf 107757643055172) (lf 56628003282983)) (node (lf 3825639465) (lf 630578717441228808) (lf 3825639465) (lf 3825639465)) (node (lf 14027432137) (lf 76974001897484) (lf 14027432137) (lf 14027432137)) (node (lf 7986896947) (lf 7248429078) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13758505101) (lf 1056893) (lf 91264968441894) (lf 13758505101)) (node (lf 1044936280432255112) (lf 3228003) (lf 135247849947210) (lf 1044936280432255112)) (node (lf 178126521466949) (lf 74772294025224) (lf 178126521466949) (lf 178126521466949)) (node (lf 50033349713947) (lf 891790799732785166) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 679959) (lf 3490065) (lf 135247849734186) (lf 679959)) (node (lf 34637770743823) (lf 3219847) (lf 34637770743823) (lf 34637770743823)) (node (lf 40136939708425) (lf 76969169567756) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 81372048408596) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 999903581619609754) (lf 3309867) (lf 8187887666) (lf 999903581619609754)) (node (lf 11289920815357227335731) (lf 5503197206) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 114362968211596) (lf 76970780409868) (lf 114362968211596) (lf 114362968211596)) (node (lf 136355079848104) (lf 127550328553494) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1324114369164197927) (lf 3293509) (lf 1107994367903744070) (lf 1324114369164197927)) (node (lf 32439015923739) (lf 639585919380340744) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107619411) (lf 78070828679182) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 84667898560538) (lf 2007157) (lf 2007157)))) (node (node (node (lf 927837191354318991) (lf 3252619) (lf 5503336490) (lf 927837191354318991)) (node (lf 26941055131685) (lf 3178861) (lf 127551536955474) (lf 26941055131685)) (node (lf 1630279) (lf 1107960283043086344) (lf 1630279) (lf 1630279)) (node (lf 6241869901) (lf 78072574001166) (lf 6241869901) (lf 6241869901))) (node (node (lf 1220629) (lf 3195173) (lf 107757643006002) (lf 1220629)) (node (lf 11879702673) (lf 3383707) (lf 11879702673) (lf 11879702673)) (node (lf 128106595147913) (lf 693631311784656908) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 3355738134) (lf 7047274567) (lf 7047274567))) (node (node (lf 1319065) (lf 3391797) (lf 135247849734194) (lf 1319065)) (node (lf 64324987412517) (lf 91268122558502) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523139655) (lf 1098955282677383180) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441399271468) (lf 8187691030) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1384489) (lf 3162443) (lf 1098987168514850886) (lf 1384489)) (node (lf 4094124085) (lf 74770146312200) (lf 4094124085) (lf 4094124085)) (node (lf 102762974726248130400632852) (lf 693632416128122894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982617780) (lf 84670583291930) (lf 1135043461982617780) (lf 1135043461982617780))))) (node (node (node (node (lf 109962438246537) (lf 68727731871803) (lf 8187691044) (lf 109962438246537)) (node (lf 57727112241161) (lf 3293523) (lf 1044943973389238342) (lf 57727112241161)) (node (lf 8523341871) (lf 74772293910536) (lf 8523341871) (lf 8523341871)) (node (lf 47834326425623) (lf 891790796242960398) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 7674638256168252850316) (lf 3211529) (lf 108857154650154) (lf 7674638256168252850316)) (node (lf 59926403915789) (lf 3457393) (lf 135248118464594) (lf 59926403915789)) (node (lf 13826064583) (lf 1044909887320637448) (lf 13826064583) (lf 13826064583)) (node (lf 6376087583) (lf 693635708220522516) (lf 6376087583) (lf 6376087583))) (node (node (lf 1269787) (lf 3211559) (lf 1044943972181000242) (lf 1269787)) (node (lf 3691421747) (lf 76969169657868) (lf 3691421747) (lf 3691421747)) (node (lf 181425459003467) (lf 747674507313201164) (lf 181425459003467) (lf 181425459003467)) (node (lf 1908841) (lf 108856349114390) (lf 1908841) (lf 1908841))) (node (node (lf 160532187676709) (lf 3408193) (lf 8188166194) (lf 160532187676709)) (node (lf 30239992635415) (lf 17247649842) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965261) (lf 1044912086343893004) (lf 7583965261) (lf 7583965261)) (node (lf 7852679219) (lf 5503533078) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1155085) (lf 68727732084845) (lf 135247849734180) (lf 1155085)) (node (lf 128104447402121) (lf 3539297) (lf 7248429130) (lf 128104447402121)) (node (lf 1515697) (lf 882780298319118344) (lf 1515697) (lf 1515697)) (node (lf 16711885015) (lf 78073513263118) (lf 16711885015) (lf 16711885015))) (node (node (lf 679957) (lf 3211535) (lf 127550328815658) (lf 679957)) (node (lf 26941189349391) (lf 3252619) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453701) (lf 639588116256112652) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 81369363791892) (lf 1827037) (lf 1827037))) (node (node (lf 6107389979) (lf 3195179) (lf 5503533106) (lf 6107389979)) (node (lf 63225878470707) (lf 3355713558) (lf 63225878470707) (lf 63225878470707)) (node (lf 59928551710789) (lf 1044912086343565324) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757367775272) (lf 108856349179926) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1324087980348211239) (lf 3547567) (lf 107760327475268) (lf 1324087980348211239)) (node (lf 12416639145) (lf 630578717978099720) (lf 12416639145) (lf 12416639145)) (node (lf 16174948557) (lf 1044912086612508684) (lf 16174948557) (lf 16174948557)) (node (lf 8255332435) (lf 134148203888662) (lf 8255332435) (lf 8255332435)))) (node (node (node (lf 1171471) (lf 1056881) (lf 1044926379994791974) (lf 1171471)) (node (lf 163830319906859) (lf 3309923) (lf 8188166218) (lf 163830319906859)) (node (lf 13691846853) (lf 1044909887320375304) (lf 13691846853) (lf 13691846853)) (node (lf 67626072629275) (lf 78072573935630) (lf 67626072629275) (lf 67626072629275))) (node (node (lf 417819) (lf 3473693) (lf 8187953194) (lf 417819)) (node (lf 11745419407) (lf 3244411) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614661) (lf 891789696731103244) (lf 114912455614661) (lf 114912455614661)) (node (lf 942183) (lf 84665750994966) (lf 942183) (lf 942183))) (node (node (lf 270365) (lf 3326251) (lf 127550328815666) (lf 270365)) (node (lf 1482805) (lf 10805198870) (lf 1482805) (lf 1482805)) (node (lf 120960239378572) (lf 76971317280780) (lf 120960239378572) (lf 120960239378572)) (node (lf 1639378441600868428) (lf 7248166934) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 11678318759) (lf 3342661) (lf 108859839037510) (lf 11678318759)) (node (lf 67623924949035) (lf 8559928836122088685576) (lf 67623924949035) (lf 67623924949035)) (node (lf 12470512453668972429395) (lf 78072573509646) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13724936101522781667380) (lf 84667361804314) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1187857) (lf 3318163) (lf 127550328553514) (lf 1187857)) (node (lf 33538124898341) (lf 3244397) (lf 134148204101714) (lf 33538124898341)) (node (lf 47834058006599) (lf 74774978379784) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241869853) (lf 1098956382189273102) (lf 6241869853) (lf 6241869853))) (node (node (lf 3557007381) (lf 3227941) (lf 1044942872669356082) (lf 3557007381)) (node (lf 11879686313) (lf 8043555114444149587984) (lf 11879686313) (lf 11879686313)) (node (lf 128107132035269) (lf 693631316616495116) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 5503221782) (lf 7047274535) (lf 7047274535))) (node (node (lf 1319057) (lf 3424565) (lf 8187953202) (lf 1319057)) (node (lf 64325255864357) (lf 8657649714) (lf 64325255864357) (lf 64325255864357)) (node (lf 43435743043599) (lf 76974001635340) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 107757643005974) (lf 1974385) (lf 1974385))) (node (node (lf 26940786663461) (lf 3195211) (lf 1107994367903809606) (lf 26940786663461)) (node (lf 8389107771) (lf 891787497707847688) (lf 8389107771) (lf 8389107771)) (node (lf 119311307415701) (lf 78070828793870) (lf 119311307415701) (lf 119311307415701)) (node (lf 136355885252788) (lf 91262820859940) (lf 136355885252788) (lf 136355885252788))))))
set_option maxRecDepth 524288 in
private def p10378 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5a405d421f83de087a28ec0a504c610ee1038098882f07040f584b7021d021e04380830116105a210c42101ba10ea19fc51d06be03d419f451d81f203dc19e40bb8176008a168c0a100cd04fe0b5813f022d0426168810882ff0b440bf41b585a206d228dc193028d082e0f1820a843b028410e82e085c7020c03242d7814606ca037c24f095a01ba168c2d7007600d416842d785ae00cc17144c38986025a038c0b300e105fe0bf81810369074e09f81d289ff05440a3420983260822084c119022e063408444bd837e12f2252c1f3094912f604284fe83ab04f40ea4189815604a409e808f035206240ea4079811e01e20cac4bd0329146610281f8881f103c0dd840a8a2f03e402e450781ba141a287c0d70a1d145613d81d88a0b064c07b805c83ff08140ff444d886e07c420e42d982c602aa115c22b04dd0a2605180968457053c275415584560a22095c4eb048102de0df82d8803b07bc22640058256058c05b815505620014282801c800b04ac0b180b702aa0ac400e8005024d0e3e051838e87d300d41f44513810a0b82252c1e703e21292287c20d0a1d007e00f80068a23115c0f8849c84df028c13740db81b6141a16cc0e705b11416060807a871f03d404c40ef81ae019204ac0850a0901ee03b807b01de0252043c405010e0ffa0c3c1ef03e60e3a091c18702450bde042808305ed014e02980408417083c105450f80ce14360ee8211047d0de607b83788a1700cc1ba4195832a051a284c37500660e2a1bbc03506ed04a609e81288a0f03dc14c44cd81ee026214cc0a3099a0a620b0c03506e5043e0e081608127060c08c40918126043c04841b1817206c20e8c20503a1087e0c9821e8577021415d4505838a01ca170c0a100c50b5616a803b006a0b3a16ac2d500660b82281c13b025113f6053806283f708140fd42b7841e078c0d9c4fd03b9017602e8146821b08140ea40ab827a049a054c0a9021a02aa0d5c0bb02d206c20acc1510221055605b807a821306840da405582b206cc0aa401d803a06ac0848054836b0adc0da4237843a019a111c223046d01c60e280708a03054425844cf82be133a268c14b099d026e07b809a854713440a242538546094a0bbc1e502f605da156c2ad0131130e261825489ff09140314055801a0152267c4cf02890aee09982ba8573028415c44fd84220a5227dc225050913e608d817903ed13de0a783de85030a5402c828104a2092a27ac03706ad13ce0af814482c30614091413782c204da1fac3f500620efa125c15f0495096626b813b02960962278c44509df00cc1f0421d843a08fa125c24b024113b612a84eb84ea0a0c08882af0289063e1e18033082906260c7818889d300d41e644e7828204621e7c035079d139601a803b079d04de09b812689c704e409344e18106018a03ac0b300e9137e017833289bb04e409444db852a02cc25a809689b302cc04b44bb82a612ce0108010878300ec173425984b2049a17fc03505fd0eee0458062856b00ec01a83d4856700d401c83ba856302dc03b42af825a056c09342ad8996018a137c24104aa09ba14fc14f0976051214dc14f052e0512139c2730422077214bc27d050a131c145c22104df018c136c09704d301f4056807683bf00ec01a83c083af08340ef81d684c702940a981dc84b3056c0a2424b828a04b40a581168473054c0a2422d82be049202bc1830235014602b8050845709bc11c422784c60962112c26304590866145822a84230abc14f41b9856a089a02fc2b30559016e159829a80b30a5c0dc402380b2008a012c05f0049009e02f802680ab016c02a410b84320842046c08d021609a4158824a835b042c0d6822504d911ae05182b8877b00e407d42e7806a0ef2132c265021504ae0b1812a85b3021403942d385a60b6423581f3094d0b660f781f108b90b4e0f581ed03d2117a15cc23b00c50a4614881b8856f0b64173803505a5044e0bd811284630a2c11842a385460ae2155c4b304ad0a660518098847706e415b823a80d302140344293899201ca10bc2990371078614981b88363085c0f041af835e06c40ab428d816209aa11ac2ab051a08d226bc13b022d135607c8098846709a40854223844608ca260c141022d12de25b81b8896306e425881448577044415d8062897f12cc04c42bd822a09dc1218066848b091403942bb848209d61458274856f0acc148428f82a21302133c26702150896112828e84bb0aec12e42a98216097415d826684bf0ac412f42a7828a017625f8098808b01740c88044848f06e4123807084c30af4130426b842e078408582a7055209aa14ec2af056d09ee159829c84a30a2c13d421d843a094212bc0b30135091626382448443088412b44d38292134625f809a899f12f4090424984420922117c2b5045d131626281b885030abc14042438442090a266c0670997131c126428785160a1a264c1b9048f091c15a8292898f0acc11d4229856608a210fc21f028d12c62588280898b0a5c261c283029113060a384bb8976044225fc25505070a2c141421f850606e410f8296897b09e413f44bb84fa09c615982708437093c10d824700e112e60a78114896f0a4c13cc2b504f109461288098896b0abc1284295852a06e2259c1b904a212c61578294895f093c256c2b5048d0b6601d803305b1) (ReplayFast.packedGroup 6 0x36403680ed036a0f04055815b02a2051413e8229027a0284095801100fa007a076c0ab02b601ac2008353014211040c984c305b20d2a036c099001603b4088815100da10140df821f080d01b60a8818b08ca087c276806c8223002c1a0835906be07bc17a800d065d03b621f840106a606fc28984c7031a110206cc079011a08ec1bd8273013102d601783b08133002c21e840306ae054420e80a10316115c275825509b20b641c5408d803608ec1bd800d022208ec1bd800b01b201e4000818908260b7416d838107fe0d1c050812b02a213ac120825500ce030404c80ed015e02d407e808d04ca098407d8193043e07341474189801613a40da82690781044606c807904e5036603c8415087a01e4201841d0456116203cc521002b00ec03c8015011d01e601d81150a3e01e411d81890832054408880d90822102c07b80ab02b60a8c05982d906fd036606c82d30a22129409e810d00fa04aa06cc151005a13b406c806d818201b40954111837e062c20881f10221062e042812a831308ec094c00b06f501e603c803b07090466050809880f300ec08c8079011f00cc0c54079825201e4100808e823305f411d837b001606241698119068a103c0884119831205f411d837b037609a4005811906cd06ee0058435069a06ec21741cb850608e20e4c0f90439040e0f38102837706ec088c151052209c425882af0221000e0e481cb000506160e0818484d3054409584ed04d10b3605080f505590b2e0048356806300c41bd42a981c60b3416582a887bf04ac19a427f810a0ae2068c27f07a101ce0688072878f13a421e42e9822a09cc20e4293850e05d61d7802907a504960f084c504f205d40924275810a06fc14942258076142a0cdc2f705720ba20c5c11907d5036610b8059044a090c13a828301b105f601983de82ab00ec277411580760af206cc0a102a213fc0338013022a04440cd80dd01b201440c5815502f909fe01483ac849f00d41eb41eb82c20e2a0c2c18503d612da117c44f009f00d41e8404d802a0504049847c809702cc027822f0032012c02684d2809f093c13f8257009e0522183c06b01060c1a1d4c03b06250c060198300835700b40d542bd80660f22143c03b005e00d41d44285806a0f1a0a6c035029909ce01a83c484a7028c26d423b807211a2105c0b305110826042846a83db054c0a341d583da03a4104417782d209ca08dc1830126046c09684d0824f0a1427f408f811e075208fc09904a6082a081c23b024d033e02b81830206033c28c41138326016413a82870226131408f8176814f029c286806284e70ff40f883f883f7028c0fd41ff814602cc206828883f7053c0ff817904e60af410680d703f5103626584e08773125c26041b380b20a0c0a380a3087606ca1dbc14f09e5035606a806105250dee1db83b8867b0dec004833c87ef020c0748292873f020c149435b856e083c0a584f8846f08ec11b4133837a04cc29242ab81ee07c41554327814602841ad430987ee00c41e841978326065c1fc430786120c9c042830686d30e84107839e814b02941b480a10819029605283e70689084e0518212892f052c10f43cb806a0f2a09dc1f302750ede01d8035076d11a601b803107a50ee61dc83f8883300cc19c43e7814e028c1a643e1886e083c21943bf87da00cc22c43a783ae149c1b2438580660f0a0ebc03b006a075a1b2c3d300620fe21a5c419070a02cc20942fd862a0a2e01a82fc82c70284121828a827304e40b1422d80660fc20ffc1ff0a1e14620c2c18504590d0e05182ac85eb02140df80b3048d0bce19a803106790b860f1829084e712e40a78272812b028c04a84af013109a613480c08257054409582e084d70e94244815f092d08260e184c900e9081620181d180660efa09dc1e503de11a209bc14f097204440bc812d03a1049e06e82048037140c09d81370036049a102c08b00c907e60f7820882c7058c0934103840a07e408181fe846f029c27042358512132c032423380620dca10dc03b063901560b6809300a9053601d83c4805705341354027804e00cc018802b07f1009e0138235076d075e01c83b683a314640eb81d0842702cc10d84d8836b00d419a41a9814e12ea083c213020e08ca0d0c083010a0c32085c34b06ca028c1a140cf8346042a064c0c9019e08da0c6c1ef052101be059806f04ad04fe17a803b05e5042601883c8805700d401783a6804f00e401580310755001e0478006803706a408440158252139c26b80ab031a06840d4813f0369001e03b81410982001c0b8801b002a009a122c15f0241045e26e84e3027206a408b40c18142025a012c0c1004905fe05183ec800b00140f8817e81a30344066824482ff0214039c1e1052212b4263852900e50466019803b079200cc01d83fb00160ce4002817f0232096607b83f082ff00ec019816b83e20fc208cc03b006612fc05083be800b0fec0e3803b006606fc0de83c307c200141e4800b06ea0ce41f880f707da0f9c0a980a501320954276821905060f7c25982590601045e08b811902d605fa294c0c700c9149e01b83b980660ee2122c24500c914960a784ce8a4703dc10e4521807600cc1f3451f806600ec1ef43fb806600dc11ac03b077106ae01983aa817b054c15b4027817a009a0b4c1ef03e60fea05dc1ab046a)) (q (ReplayFast.packedGroup 6 0x106004802b0086010405383e900b20a0c0f0827904960dda053c44907220aac24440a588560ee421240018982052c05480010113085c02a8221072e022426c40018982052c00081c70146094c10b818905ae0a4411080ff04f6025c0ed80b1036202ec15282bf04c2081c1de409989c208fc01a821107c60cdc1f2820f04c50246178832b065a02f4192406b80d603b403bc03506060a4426381c909c101ae09d80a3042e090c27083a9042e088401a83050366054c17540458982052c148827b008a019424784a3093e11ec03b839c80cb094c1b481aa808b13040a5804507d2015602c82830a3609ac2584045852209ec12981ab008a0e64107839a808b0164141851b0016034a021c041091e0e74140847a8083085c110829100be131c0e380a304a6138417c82fb058a026415b80a70512059c05c80e101be0a32017c3c9085e02dc20e4025822e02ac00f802502fa02b4017804103420a4407984c700b6010c0c1809300ae01540968157039e068c10180ef03f9010e02184fd08420192021c2ed0692040c1a8402f804a00ba020c1bf079500be010817c804b007c08b80ab01f200940b58031060e042403182ad048208fc07b8283096a084422783570a3a07b2012c0f9022e02ac01781bf01b606fc00f80250306024c02b805502ae0694021804101ca0112012c01f02c6029401d845108c60d6418b8025071900be07c8117015600bc035808783de07cc233406b803e03c2017c0f9015201ac08b801f012202ac05180f1005607cc0178183010e05cc16140f9822e02ac01081090146007c183816b001603e41bd4109891e005422c40f3861a10e411b834e81e3058c07880f305ee0ae419840f389b60bd40c540f18522131c051825309c2066a076c1e503de12aa06dc03b08c1034e01c837c819b071427840c3838a139205fc1bf038a121a05ac1c5050102be01d8110815b04f422640038212000a053c1e306b5029601a83f2813707bc089408f8166026a046c15f098901de0f1828080df057c092404f850a109a001c0030155001e0f981f106d9000e001807703d5000e03780070006013c21e8459083a113c051815f0535013e274803507ae00d41e2826f05060edc1e84007809e001c1c5804f000e0582014c4df06ad001e003804f000606dc015805302be046c1494007811e013c0148003000e002c05281bd08a2107c230835902be0232052c0a502be0494258845902a60d5a052c295096a06ec20d408f809e051a044c0a1021501ee0f88490809f00ec0148007011d00c61f380a5086100a603b81eb0052000c03b804f011201ec01883c681130c3c18c83150266053c0c2831709e60c7413e827104f612e409b817b0635014e22781ef08a900ae09d80ec8053000c027802b00ee0e9c04482fd00a60a1c1d7841d08be00a406d405382be0474049818300ae033c08d816d028606f40c88053014d0226169808908ba07041404089806a06141ed402f862a07bc18f402b80ee013c01583150006057c1d38459005e002c1ab402b8006013c03b815f02760a2c01a80ad078a0f741eb83d9059e083c0c980a30292047c261827d01e203cc05784c704f6018c0d581d9011200aa056c1bd0249029e230802f06b1022e050835480f7093c22c404f80ee113c0278077844a01be00181150a4200ec0af803300de0fc407b83ed014613dc153406f800601bc08a8521005a00cc01d815f00ee01ec0e081bd011603dc0bf82a70296015c1d5408b894e127406783b480f7046c1da83b301ee062203bc033019a034c14c83ec80df0454019803b00de0fb4283822c80df00ec0c6403182be04d414f4003800602aa012c1a902a6083c10c82a10355000e0018025039500be11c84fb035100960aa800380de07ac037800300620084001c1d100de000c0938145089d000e03781d1000600940da811702e900960128035005e0f3408b84e3075a0ccc0ad819301420a5c0a44025816a1102001c06f000600c40018021807204a2001c1d1039a01bc00f800308ae113c1ab83150116029c22c4003806a0cd40f781d7006a007c01083d50142022c1dd82b9047a08fc0dc84b50006025c056807700f6009406180bf0581075e00f828a83a305f40378272839b01bc0e640b5822e02d20e6c11108bd01be037852083970f3c222403187a6002c018414783ae0d92053c26f0686054c14180a7040e051a0e4c0a101460cea0ddc355014209b415c41b588da005421e41ab814607720c6c03307dd062e050836e8313028c25f417d883a0054216416b8922005422f4109801a058c1bd816b00120ac403e817d0212072427a417d886e0db4166845e82d700341fa8163801a075a07cc0f9055905161348356818f031c2014127806a0f7419a83d1028a064c0934145878a058c19a40db87a6036c1f6413d83e607bc2114111806a0f7200ec1f3003903b6252845f03c6116a06cc16b07a500a60148033075d031e00a840881570f04102409985c2083c28a407985ce100a037c03b002b074400a8079057a01bc1c28301010600cc04c80a1067102660198259055901be01983c300120c041ba83f1010602cc07b806f07da031c11a407980f2023c08b81aa811b072c1374079857a0fec005803302fa09a419c406d837e09fa00fc079045e006e00d823b00f20dec046800b0132) (ReplayFast.packedGroup 5 0xfc033402f8166136c0308246804b0f1c00082928037111400d8314804300241ba401d810e1162006c35f03de0d5a002c05303e601ea000c0250002001400681bf038a10a2006c001000a02b410b8249015600bc0a68005800200940558005037e071405f848308f211c40518193088e03dc283805d090a052c02b400580020094055800d0062015c0a58021010e0164141803900da0bd400e80050a36114a01cc4930a3612a2018c0ab004a0004006802b0042036c03682f5003a0014127401d874a00241b8400d8146007401881830126015c096814b007214440428213008207c4227838b001a05dc0cb85168083144422f84810742036400680e702ee03d404a403981460a4410b82d7098e016c110820d008212740d9848c8063028c015829104a6131c018806d04ea01a40c480c505960e2a018c49d08ae141c24d401d8072024c02b812d029600c400e81f303de014c267818707ba0034091819502d100c602b814b012604b40c180a305220b5c263805b041a00c4020c08500d2073c06b820303f900e601582090063094c0c48031001a0aca018c3a301ee0e32010c49908b200142514001804a00040208001015600c40a0809309ce05e405680250522017c0108431083a0f8421980dd03ed008605680a500720dec0068020806300040128031008307140274031800202b4055814d083a0c2c1cf80e70791008601d8383016a106a000c025015600c400081c500aa008422284810a0e0132010c141012601ac27381810982052c01c837b001a00840218157041605bc0e98255049a01f414184c709fa146c1b0400180020efc0b1800100620504049802b0982052c01280ab008a0222000c0310282024c01584c1029602ac05182170522088413d800100ca00341bd838f09aa117a000c163015600c40a08093005600942608253006a139c0c08045035e055c0cc816502e206241bc8000806300940558031038607140208055889200ec23d40418146010402b80cf0296122c22584750a0a11fa020c041010601ac02a8343088a03dc240406b888611dc283847280ab028c010809880870e4c1c385070729010619083110a0e0c8a018c0ab004a00c40678093025a015c0a582d300860104250845907ee0ca2020c0ab004a00c40678093025a015c0a5804100860b4c004807680870b4c10b82210522131c05184e100860cb40d9832480870b4c14884c70146138417f841704350106169821703c2088413c8041014e04841358043073a023c22c404383c209e402a810f092901061698291098e028c12984e1027d00c601280ab0056010403580310522131c27080910651))) (q (q (ReplayFast.packedGroup 4 0xc4c10f815100120bba00bc01303de02ba009c44f001e01e401280130716047400d808304261162009c11d089e006c041801182560b2a007c00f09ca1114007c02500f200ac0fa801d002e006418480190022003c01f801306f500660058011838a008c01e801109b600640454011871200441974023838a0a4426380590432034401480190045005e00480170062009c01e804101420bca020c04106f500c60e28327008e0a442638295053a12d402c821900c6019c04b84bf010201fc05880fd006200f407182d504b6097412f826104ce041c07d821505ca07e416f403181a200a401882a88083071414a84b5097e135419f801108a900e615a8510803b00e4005802b00f200740124039847605da00ec005001a054405082bb003a14440f78464803b0b4c0fd801c805708bc149802500f200ac01c800f038a002c004803f00de004c1fc403f84660cf201cc22f007a071400c801106be0d7404d8356803307140f084ad052a12d402c82830462094405984db02be023412284f304ae01d403880c1013e027400c819d034e04c4097810501d60b2416381ac804700c4008401382be012a008c1c50522131c14a84b500b20a0c10c80a1057214040a88011002613fc08c84e100ce01fc0ae80230092067c080822300a100c605081510026) (ReplayFast.packedGroup 3 0x3c01d80c680170044011800f003a00dc1bd800b007600541b1402383a2007600880c3019a004200dc24304420b4406581188023077c0c7400d83d20042003c00700190066155800e802f075400740138066003a000c3b5000211ba008c00f042e03a407b8221044e0354266400f801e01e400981bf002e020c0088019006a0dcc0ff83d6803300d415a83d1027200241ef83cc802301e400b8083001e004c0df845700220e2c0ff84588023113c09c80110879005e007801f05f9004e03c8017042e090c009800f003200d40eb82e3005e0dca00cc079004a005c10b82430026003c00c84e100120c9a00cc01f063e)) (q (ReplayFast.packedGroup 2 0xfc400c80208003002c17480ab0006003c008801d04ee085c25281f1000e028401680c900e6000425e807d0072043409681590009007600780ab05d2004400d8418802b000c00982e8802300ec007c003001e0ba2001c0030021002e001801d0022008c007801f0016009401d8015064a12440418522804b) (q (ReplayFast.packedGroup 1 0xc1748001000e085c009803b00360fc4006800906d5001e007803b00020ba4001800b0a12006400b84a6800b0b4c000c00300160ba40088001002a) (ReplayFast.packedGroup 0 0x1400780ab0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10378 : (runProg 5 (evenMask 217) (s10378,get4 s10378 0) p10378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h67 h75 h82 h89 h105 h114 h115 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u85 := (R u119 (R u117 (R u113 Z2720 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s10378 := ⟨⟨⟨⟨⟨Z141,Z3035,(R (R Z7512 u82 82) u89 89),Z141⟩,⟨Z991,Z3665,(R (R Z7781 u105 105) u125 125),Z991⟩,⟨(R u32 Z1531 32),(R (R Z6772 u75 75) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2180,(R Z7096 u89 89),Z2180,Z2180⟩⟩,⟨⟨Z354,Z3328,(R (R (R Z7638 u85 85) u89 89) u118 118),Z354⟩,⟨Z1101,Z3816,(R (R Z7825 u105 105) u118 118),Z1101⟩,⟨(R (R Z1788 u3 3) u33 33),Z6853,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2385 112),(R (R Z7157 u105 105) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3495,(R (R Z7696 u89 89) u125 125),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1244 96),Z4809,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1860,(R (R Z6948 u82 82) u89 89),Z1860,Z1860⟩,⟨(R u49 Z2589 49),(R (R Z7321 u75 75) u89 89),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z894,Z3589,(R (R Z7718 u89 89) u118 118),Z894⟩,⟨Z1325,(R (R Z6505 u89 89) u105 105),Z1325,Z1325⟩,⟨(R u119 Z2009 119),(R Z7008 u125 125),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2865 u55 55),(R (R Z7363 u75 75) u105 105),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z3126 u53 53),(R (R (R Z7539 u82 82) u101 101) u105 105),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1003,Z3715,(R (R Z7790 u118 118) u125 125),Z1003⟩,⟨(R u96 Z1604 96),(R Z6811 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7120 u89 89) u101 101),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z3372,(R Z7654 u85 85),(R u9 (R u1 Z408 1) 9)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z3830,(R (R Z7836 u118 118) u125 125),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6864 u105 105) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2432 112),(R (R Z7177 u75 75) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u9 Z624 9),Z3506,(R (R Z7700 u89 89) u118 118),(R u9 Z624 9)⟩,⟨Z1258,(R Z6059 u89 89),Z1258,Z1258⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6971 u85 85) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2634,(R (R (R Z7336 u75 75) u85 85) u105 105),Z2634,Z2634⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z3616,(R (R Z7731 u89 89) u125 125),(R (R Z909 u2 2) u50 50)⟩,⟨Z1375,Z6713,Z1375,Z1375⟩,⟨(R u48 Z2050 48),(R (R Z7017 u105 105) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2904 49),(R (R (R Z7372 u75 75) u101 101) u118 118),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z3208 u118 118) u125 125),(R (R (R Z7551 u82 82) u105 105) u125 125),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1038 u82 82),Z3765,(R (R (R Z7802 u101 101) u105 105) u125 125),(R Z1038 u82 82)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6830 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2286 112),(R Z7140 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z3388,(R (R (R Z7668 u85 85) u105 105) u118 118),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1159,Z3861,Z1159,Z1159⟩,⟨Z1820,(R Z6896 u118 118),Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R (R Z7247 u89 89) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z694,Z3521,(R (R Z7706 u89 89) u101 101),Z694⟩,⟨(R u9 Z1270 9),(R (R Z6250 u75 75) u89 89),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z1931,(R Z6979 u85 85),Z1931,Z1931⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7345 u75 75) u89 89) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z3632,(R Z7770 u101 101),(R (R Z959 u3 3) u17 17)⟩,⟨Z1475,(R Z6724 u105 105),Z1475,Z1475⟩,⟨(R u112 Z2071 112),(R (R Z7030 u118 118) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2911 49),(R (R (R Z7382 u75 75) u105 105) u125 125),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R u112 (R u96 Z3306 96) 112),(R (R Z7633 u85 85) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z3774,(R (R Z7818 u105 105) u118 118),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6834 u89 89) u118 118),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R (R Z2342 u101 101) u105 105) u125 125),(R Z7149 u101 101),(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3458,(R (R Z7673 u85 85) u118 118),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1210 32),Z3870,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1847,(R (R Z6925 u75 75) u105 105),Z1847,Z1847⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),(R (R Z7300 u75 75) u105 105),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3561,(R (R (R Z7713 u89 89) u105 105) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1312,(R (R Z6268 u75 75) u105 105),Z1312,Z1312⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z6986 u89 89),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7350 u75 75) u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3644,(R Z7776 u105 105),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1486,Z6745,Z1486,Z1486⟩,⟨Z2136,(R (R Z7067 u75 75) u125 125),Z2136,Z2136⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7437 u89 89) u105 105),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3052,(R (R (R Z7515 u82 82) u89 89) u105 105),(R (R Z164 u2 2) u3 3)⟩,⟨Z992,Z3668,(R Z7782 u118 118),Z992⟩,⟨(R u96 Z1558 96),(R (R Z6774 u75 75) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2182,(R (R Z7107 u85 85) u89 89),Z2182,Z2182⟩⟩,⟨⟨Z378,Z3335,(R (R (R Z7642 u85 85) u89 89) u125 125),Z378⟩,⟨Z1102,Z3823,(R (R (R Z7826 u105 105) u118 118) u125 125),Z1102⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z6855 u125 125),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2388 112),(R Z7162 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3496,(R (R Z7697 u89 89) u101 101),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1245 96),Z5320,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1869,(R (R Z6951 u82 82) u101 101),Z1869,Z1869⟩,⟨(R u49 Z2590 49),(R (R Z7325 u75 75) u105 105),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3613,(R Z7720 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1330,(R (R Z6506 u89 89) u105 105),Z1330,Z1330⟩,⟨(R u119 Z2022 119),(R (R Z7009 u101 101) u105 105),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u49 Z2898 49),(R Z7367 u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z3130 u53 53),(R (R Z7546 u82 82) u105 105),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1005,Z3756,(R Z7796 u125 125),Z1005⟩,⟨(R u32 Z1642 32),(R (R Z6822 u85 85) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2253 48),(R (R Z7121 u89 89) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3378,(R (R Z7659 u85 85) u125 125),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z3831,(R (R Z7847 u118 118) u125 125),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6866 u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),(R (R Z7181 u75 75) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u9 Z630 9),Z3510,(R Z7703 u89 89),(R u9 Z630 9)⟩,⟨(R u9 Z1260 9),(R Z6189 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1924,(R (R Z6974 u85 85) u101 101),Z1924,Z1924⟩,⟨Z2635,(R (R Z7337 u75 75) u85 85),Z2635,Z2635⟩⟩,⟨⟨Z936,Z3617,(R (R Z7732 u89 89) u125 125),Z936⟩,⟨(R u32 Z1418 32),(R Z6715 u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2058 112),(R Z7020 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2907 49),(R (R Z7377 u75 75) u105 105),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R u48 (R u32 Z3274 32) 48),(R Z7578 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1039 u82 82),Z3767,(R (R Z7803 u101 101) u118 118),(R Z1039 u82 82)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6831 u89 89) u101 101),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2312,Z7142,Z2312,Z2312⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z3395,(R (R Z7670 u85 85) u105 105),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1160,Z3866,Z1160,Z1160⟩,⟨Z1821,(R Z6906 u89 89),Z1821,Z1821⟩,⟨(R u112 Z2478 112),(R (R Z7273 u105 105) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z702,Z3522,(R (R (R Z7707 u89 89) u101 101) u118 118),Z702⟩,⟨(R u9 Z1273 9),(R (R Z6252 u75 75) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z1934,(R Z6982 u89 89),Z1934,Z1934⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z7346 u75 75) u89 89) u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z3635,(R Z7773 u101 101),(R (R Z960 u3 3) u17 17)⟩,⟨Z1481,(R Z6737 u89 89),Z1481,Z1481⟩,⟨(R u9 Z2093 9),(R (R Z7057 u75 75) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2913 49),(R (R Z7387 u75 75) u125 125),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3320,(R (R (R Z7635 u85 85) u89 89) u101 101),(R u69 Z329 69)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z3793,(R Z7820 u105 105),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6836 u89 89),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2349 48),(R (R Z7151 u101 101) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3488,(R (R Z7679 u85 85) u118 118),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1221 32),Z3875,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1848,(R (R Z6927 u75 75) u118 118),Z1848,Z1848⟩,⟨(R u49 Z2577 49),(R Z7301 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3563,(R (R Z7715 u89 89) u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1315,(R Z6405 u89 89),Z1315,Z1315⟩,⟨Z1977,(R (R Z6987 u89 89) u118 118),Z1977,Z1977⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7351 u75 75) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3649,(R (R Z7777 u105 105) u118 118),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1489,(R Z6747 u125 125),Z1489,Z1489⟩,⟨Z2144,(R Z7071 u89 89),Z2144,Z2144⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7443 u89 89) u125 125),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3080,(R (R Z7516 u82 82) u89 89),Z186⟩,⟨Z993,Z3670,Z7784,Z993⟩,⟨(R u32 Z1573 32),(R (R Z6778 u75 75) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2203,(R Z7118 u89 89),Z2203,Z2203⟩⟩,⟨⟨Z400,Z3339,(R (R Z7652 u85 85) u101 101),Z400⟩,⟨Z1105,Z3826,(R (R Z7831 u105 105) u125 125),Z1105⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z6856 u101 101) u105 105),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2389 112),(R (R Z7166 u118 118) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z616 u75 75),Z3498,(R (R Z7698 u89 89) u105 105),(R Z616 u75 75)⟩,⟨Z1255,Z5957,Z1255,Z1255⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6952 u82 82) u105 105),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u49 Z2591 49),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3614,(R (R Z7722 u89 89) u125 125),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1349,(R (R Z6507 u89 89) u105 105),Z1349,Z1349⟩,⟨Z2030,(R (R Z7011 u101 101) u118 118),Z2030,Z2030⟩,⟨(R u49 Z2901 49),(R (R Z7369 u75 75) u125 125),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3158,(R (R (R Z7547 u82 82) u105 105) u118 118),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1014,Z3763,(R (R Z7797 u101 101) u105 105),Z1014⟩,⟨(R u96 Z1649 96),(R Z6823 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2269 112),(R Z7122 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z3380,(R (R (R Z7660 u85 85) u101 101) u105 105),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1148,Z3842,Z1148,Z1148⟩,⟨Z1818,(R (R Z6868 u105 105) u125 125),Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R (R Z7240 u89 89) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u9 Z631 9),Z3517,(R (R Z7704 u89 89) u125 125),(R u9 Z631 9)⟩,⟨(R u9 Z1264 9),(R Z6191 u89 89),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z1927,(R (R Z6975 u85 85) u105 105),Z1927,Z1927⟩,⟨Z2638,(R (R Z7343 u75 75) u89 89),Z2638,Z2638⟩⟩,⟨⟨Z943,Z3619,(R (R Z7741 u101 101) u105 105),Z943⟩,⟨(R u32 Z1424 32),(R Z6719 u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2067 112),(R (R Z7021 u105 105) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2908 49),(R (R (R Z7378 u75 75) u105 105) u118 118),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),(R u48 (R u32 Z3280 32) 48),(R (R Z7581 u89 89) u105 105),(R u69 Z277 69)⟩,⟨(R Z1041 u82 82),Z3769,(R (R Z7810 u101 101) u118 118),(R Z1041 u82 82)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6832 u89 89) u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2313,(R Z7144 u125 125),Z2313,Z2313⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z3397,(R (R Z7671 u85 85) u105 105),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1162,Z3868,Z1162,Z1162⟩,⟨Z1822,(R (R Z6921 u75 75) u89 89),Z1822,Z1822⟩,⟨(R u112 Z2487 112),(R (R Z7277 u105 105) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z773 u75 75),Z3524,(R (R (R Z7711 u89 89) u101 101) u125 125),(R Z773 u75 75)⟩,⟨(R Z1276 u17 17),(R (R Z6265 u75 75) u105 105),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z6984 u89 89) u101 101),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7347 u75 75) u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z3639,(R Z7774 u101 101),(R (R Z962 u3 3) u17 17)⟩,⟨Z1483,(R Z6741 u105 105),Z1483,Z1483⟩,⟨(R u9 Z2096 9),(R (R Z7061 u75 75) u105 105),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2946,(R (R Z7404 u82 82) u105 105),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3322,(R (R (R Z7636 u85 85) u89 89) u105 105),(R Z351 u67 67)⟩,⟨Z1096,Z3810,(R (R Z7822 u105 105) u125 125),Z1096⟩,⟨Z1765,(R Z6837 u89 89),Z1765,Z1765⟩,⟨(R u48 Z2350 48),(R (R Z7153 u105 105) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z459,Z3489,(R (R Z7690 u89 89) u105 105),Z459⟩,⟨(R u96 Z1235 96),Z3881,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1854,(R Z6935 u89 89),Z1854,Z1854⟩,⟨(R u49 Z2578 49),(R (R (R Z7309 u75 75) u82 82) u89 89),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3564,(R (R Z7716 u89 89) u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1316,(R Z6407 u89 89),Z1316,Z1316⟩,⟨Z1978,(R Z6989 u89 89),Z1978,Z1978⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7352 u75 75) u89 89) u125 125),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z989,Z3661,(R Z7779 u105 105),Z989⟩,⟨(R u32 Z1520 32),(R (R Z6768 u75 75) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2159,(R Z7081 u125 125),Z2159,Z2159⟩,⟨(R Z2995 u121 121),(R (R Z7473 u105 105) u125 125),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3115,(R (R (R Z7521 u82 82) u89 89) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨Z999,Z3704,(R Z7786 u125 125),Z999⟩,⟨(R u32 Z1581 32),(R (R Z6799 u82 82) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2204,(R Z7119 u89 89),Z2204,Z2204⟩⟩,⟨⟨Z403,Z3352,(R (R Z7653 u85 85) u105 105),Z403⟩,⟨Z1114,Z3829,(R (R Z7832 u105 105) u125 125),Z1114⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6863 u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2405 48),(R Z7173 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z618,Z3500,(R Z7699 u89 89),Z618⟩,⟨(R u9 Z1257 9),(R Z6057 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6960 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2628,(R (R Z7334 u75 75) u85 85),Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3615,(R (R (R Z7726 u89 89) u118 118) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1374,(R (R Z6508 u89 89) u105 105),Z1374,Z1374⟩,⟨(R u48 Z2044 48),(R Z7016 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2902 49),(R (R (R Z7370 u75 75) u101 101) u105 105),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z247,Z3163,(R (R Z7550 u82 82) u105 105),Z247⟩,⟨Z1025,Z3764,(R (R (R Z7798 u101 101) u105 105) u118 118),Z1025⟩,⟨(R u96 Z1652 96),(R Z6829 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2274 112),(R (R Z7127 u89 89) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3384,(R (R Z7667 u85 85) u105 105),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1151,Z3854,Z1151,Z1151⟩,⟨Z1819,(R Z6890 u89 89),Z1819,Z1819⟩,⟨(R u112 Z2472 112),(R (R Z7241 u89 89) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u9 Z637 9),Z3519,(R (R (R Z7705 u89 89) u101 101) u105 105),(R u9 Z637 9)⟩,⟨Z1267,(R (R Z6249 u75 75) u89 89),Z1267,Z1267⟩,⟨Z1930,(R Z6976 u85 85),Z1930,Z1930⟩,⟨(R Z2652 u50 50),(R (R Z7344 u75 75) u89 89),(R Z2652 u50 50),(R Z2652 u50 50)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z3620,(R (R Z7753 u105 105) u125 125),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1444 96),(R Z6720 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2070 112),(R Z7022 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2910 49),(R (R Z7380 u75 75) u105 105),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩⟩,⟨⟨⟨Z300,(R u48 (R u32 Z3284 32) 48),(R Z7582 u89 89),Z300⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z3773,(R (R (R Z7811 u101 101) u118 118) u125 125),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6833 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2315,(R (R Z7147 u101 101) u118 118),Z2315,Z2315⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3455,(R (R (R Z7672 u85 85) u105 105) u125 125),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u119 Z1193 119),Z3869,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1845,(R Z6923 u75 75),Z1845,Z1845⟩,⟨(R u49 Z2496 49),(R (R Z7296 u75 75) u89 89),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3525,(R (R Z7712 u89 89) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1307,(R (R Z6266 u75 75) u105 105),Z1307,Z1307⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z6985 u89 89) u105 105),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z7348 u75 75) u89 89) u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3641,(R (R Z7775 u101 101) u125 125),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1484,Z6742,Z1484,Z1484⟩,⟨(R Z2104 u33 33),(R (R Z7063 u75 75) u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2971 u50 50),(R (R Z7436 u89 89) u101 101),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩⟩,⟨⟨⟨Z353,Z3326,(R (R Z7637 u85 85) u89 89),Z353⟩,⟨Z1100,Z3813,(R (R Z7824 u105 105) u118 118),Z1100⟩,⟨Z1770,(R (R Z6838 u89 89) u125 125),Z1770,Z1770⟩,⟨(R u48 Z2352 48),(R Z7155 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R u9 Z465 9),Z3491,(R Z7691 u89 89),(R u9 Z465 9)⟩,⟨(R u96 Z1238 96),Z4808,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1856,(R Z6945 u125 125),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R (R (R Z7313 u75 75) u82 82) u105 105),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3566,(R (R (R Z7717 u89 89) u105 105) u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1322,(R (R Z6503 u89 89) u101 101),Z1322,Z1322⟩,⟨Z1990,(R (R Z6991 u89 89) u125 125),Z1990,Z1990⟩,⟨Z2840,(R (R Z7355 u75 75) u105 105),Z2840,Z2840⟩⟩,⟨⟨Z990,Z3663,(R Z7780 u105 105),Z990⟩,⟨(R u32 Z1523 32),(R Z6770 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2177,(R (R Z7088 u82 82) u105 105),Z2177,Z2177⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7490 u82 82) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10378 ok10378)
