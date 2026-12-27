import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32800 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3260711) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 6715326497336932417564) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 1157533965012746248) (lf 13893181639) (lf 13893181639)) (node (lf 7583899689) (lf 8781388851895389683734) (lf 7583899689) (lf 7583899689))) (node (node (lf 112711552835717) (lf 3342675) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 8043555122140730982430) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200838) (lf 1157560355305472038) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507057660081) (lf 9224480007033692536858) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 9150485872852442087464) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9002650693891923230728) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243630651) (lf 137450899849266) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 121506572230797) (lf 6862891436130552741904) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 8043681238323460374586) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 675618014397382670) (lf 14832853205) (lf 14832853205)) (node (lf 3285391) (lf 9224480056511715786868) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989886728896521) (lf 3227955) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 792726454291169416) (lf 8043555121041219354652) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 972891882211819656) (lf 1157559254048997388) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68726792478765) (lf 8781451902290172985366) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105863934074890) (lf 3162467) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1378133375436873762) (lf 7527109338470707314718) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16174948559) (lf 14093918290) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 8781451909986754379812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117659959279767) (lf 1143997876691820568) (lf 117659959279767) (lf 117659959279767)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 115457848393736) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084797) (lf 134154512400466) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 105014032031895) (lf 7600842263873569800208) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 9298077857433082495048) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 8781388847497343172622) (lf 6376054815) (lf 6376054815)) (lf 3244301))) (node (node (node (lf 1138699) (lf 3473729) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025420) (lf 7527109337371195686940) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12175328519692063694858) (lf 738678859641421846) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131957301805228) (lf 7748380193164053757978) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 82209907429036952849072140) (lf 3342703) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025331) (lf 7896134291938117009438) (lf 134702591025331) (lf 134702591025331)) (node (lf 14631469267) (lf 16778272890) (lf 14631469267) (lf 14631469267)) (node (lf 140204444672215) (lf 9076861023945032040484) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738724379) (lf 1080959575597105187) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064487963) (lf 9371873826633658515502) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398212635) (lf 9224479997138087886856) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243729007) (lf 1107983372787466290) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319071) (lf 5829873772398985314328) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 9298140911126400680014) (lf 466993) (lf 466993)) (node (lf 778321) (lf 134149948997646) (lf 778321) (lf 778321)) (lf 3326231))) (node (node (node (lf 42333143965709) (lf 3162443) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 7896161312436369653788) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472298815628) (lf 17248239642) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114734831) (lf 7748524308352129875994) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147990681) (lf 3375481) (lf 12147990681) (lf 12147990681)) (node (lf 34638307680295) (lf 9371927861033094037534) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 1126015366369067090) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950812216) (lf 945847186716442662) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 963886874261880867) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 115458116829196) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105473) (lf 9076870049835984470086) (lf 2105473) (lf 2105473))) (node (node (lf 810742502202318980) (lf 7527046284777389129752) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105521) (lf 9372063014101892137072) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 1098956382189207566) (lf 2105561) (lf 2105561)) (lf 3473693)))) (node (node (node (node (lf 9463472261) (lf 3408169) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 7600770212876601507868) (lf 2751782921) (lf 2751782921)) (node (lf 598087) (lf 1107974028146950152) (lf 598087) (lf 598087)) (node (lf 197919609782312) (lf 747680006481952790) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 11946434610) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731607728) (lf 8781397866791225835556) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1252047977422454807) (lf 3473791) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135802505322647) (lf 9150512894450206359592) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 84671522357256) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445884986) (lf 130855172161606) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 17044242358287) (lf 6862900443329807499280) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 9371873833230728282170) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 9076473702282449567758) (lf 14832804045) (lf 14832804045)) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7600842270470639566876) (lf 1417261) (lf 1417261)) (node (lf 43435877294091) (lf 747686058359308302) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129722466349) (lf 1071939182068842518) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 3309923) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12483723443) (lf 8043618172535514284062) (lf 12483723443) (lf 12483723443)) (node (lf 14027432081) (lf 17248911468) (lf 14027432081) (lf 14027432081)) (node (lf 138554908508340) (lf 8781541981979301953572) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10330573028833030774792) (lf 819741997224189982) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639513) (lf 8043618181331607306286) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 135249057988616) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 134156257230956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014031999119) (lf 7896026197850478526480) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 9150512912042392404040) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 91268994875406) (lf 14967070935) (lf 14967070935)) (lf 3244303))) (node (node (node (lf 1812062219) (lf 3178821) (lf 1812062219) (lf 1812062219)) (node (lf 61026184060967) (lf 8043618171436002656284) (lf 61026184060967) (lf 61026184060967)) (node (lf 7315497035) (lf 10805755926) (lf 7315497035) (lf 7315497035)) (node (lf 69826572574827) (lf 97866870046746) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 97316511015053) (lf 3482023) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322573477) (lf 9298086841542593069086) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820755) (lf 1157554858552557618) (lf 6241820755) (lf 6241820755)) (node (lf 136905775308983) (lf 108862791794726) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738707979) (lf 1116991671687872547) (lf 50031738707979) (lf 50031738707979)) (node (lf 67623924949019) (lf 9372026949020989390894) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 9224047653772882788364) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634747966) (lf 8781713126461723738162) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 303139) (lf 9297861658262689251352) (lf 303139) (lf 303139)) (node (lf 1564857) (lf 9372062995410194464846) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 801718803963985934) (lf 1056857) (lf 1056857)) (lf 3473689))) (node (node (node (lf 9887797121270329483274) (lf 3342667) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176731410574) (lf 9298122869240100470812) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 44535523139599) (lf 11006148641) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507191861423) (lf 9076689881661633511450) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295670937) (lf 3539321) (lf 14295670937) (lf 14295670937)) (node (lf 34638307581975) (lf 7600842277067709333544) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 1126029660020228204) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284664) (lf 1125991174495617062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952629915) (lf 1117024657037197347) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 9298086854736732602422) (lf 4094074925) (lf 4094074925)) (node (lf 999920078253867162) (lf 135249326424076) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1056881) (lf 1108015258624950346) (lf 1056881) (lf 1056881))) (node (node (lf 1368103) (lf 7896026202248525037592) (lf 1368103) (lf 1368103)) (node (lf 178126521466952) (lf 1319041) (lf 178126521466952) (lf 178126521466952)) (node (lf 9445732885817342951584) (lf 9076861011850404134926) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440927)))) (node (node (node (node (lf 11074117765) (lf 3506477) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 663625) (lf 1157507577001721868) (lf 663625) (lf 663625)) (node (lf 7315742795) (lf 10066935830) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 13288611910) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 11006459940) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985504407) (lf 711647908310794256) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 9372026945722454507560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 7305649318299359805448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578660539) (lf 14093533258) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 8043492064049366286352) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 9150566947541339553850) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 8781343811501069385742) (lf 14832738461) (lf 14832738461)) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 6862999529118679597084) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979639883) (lf 17248141326) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749316948012) (lf 9003083047152732979222) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354310794) (lf 3309929) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64325255864371) (lf 9371783745845017919518) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 16375513121) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 1071946878650236964) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280507017) (lf 1116979577059827742) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 8855337970971087274030) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 7748524298456525225992) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 135255903092846) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843104918) (lf 7600959357463881646096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9372062992111659581512) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 8707610878401625505806) (lf 14967038159) (lf 14967038159)) (lf 3457297))) (node (node (node (lf 10403029131) (lf 3293509) (lf 10403029131) (lf 10403029131)) (node (lf 61026049777679) (lf 9371783744745506291740) (lf 61026049777679) (lf 61026049777679)) (node (lf 6241755149) (lf 1062938032812687382) (lf 6241755149) (lf 6241755149)) (node (lf 62129856700463) (lf 129752707727386) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316510998665) (lf 3277173) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443187381) (lf 9298113863140357341214) (lf 16443187381) (lf 16443187381)) (node (lf 14564368595) (lf 141300532330566) (lf 14564368595) (lf 14564368595)) (node (lf 16577650871) (lf 130853024677926) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404369013426501148682) (lf 1144014369366392867) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 138001394393243) (lf 9371864822732938641460) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 9224065668171392303116) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889967) (lf 9224443991430813040690) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 29140078370853) (lf 6641539518842936737816) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 9150666042126304673878) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 9002812826777043746830) (lf 1827025) (lf 1827025)) (lf 3195163))) (node (node (node (lf 112709673787531) (lf 3539277) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719401) (lf 9298140883638609985564) (lf 3288719401) (lf 3288719401)) (node (lf 52232104534031) (lf 11140382753) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203773255855) (lf 8781596019677272358938) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670917) (lf 3277179) (lf 14295670917) (lf 14295670917)) (node (lf 101717107957927) (lf 7896026211044618059816) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 9076428662987640897544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 9076870032243798425638) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 5829855753602429288464) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 9150548930943806783542) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 9076599801972504543244) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 9003083080138081812562) (lf 2105585) (lf 2105585))) (node (node (lf 1324087980348203042) (lf 7896107267041817853976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1630279) (lf 725157614459142152) (lf 1630279) (lf 1630279)) (node (lf 1958087) (lf 84672461881366) (lf 1958087) (lf 1958087)) (lf 3195173)))) (node (node (node (node (lf 40133852274697) (lf 3457327) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121808009) (lf 6862945485923151052828) (lf 97318121808009) (lf 97318121808009)) (node (lf 118761216090310) (lf 801729253753634828) (lf 118761216090310) (lf 118761216090310)) (node (lf 13355992209000642732106) (lf 134150485868566) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 43433863553039) (lf 3473761) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 7896026205547059920926) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 1056842) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 134151425392676) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100066162573463) (lf 927820693310300176) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825655849) (lf 8043618180232095678508) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 747672309900558344) (lf 8120901719) (lf 8120901719)) (node (lf 138555311210682) (lf 16509747274) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 86441664234464075638292494) (lf 6420241635954756255760) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 9372080998813587701818) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 6567779558648170446862) (lf 8523604059) (lf 8523604059)) (lf 3211529))) (node (node (node (lf 900803498022609028) (lf 3350935) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304812884133) (lf 7896026204447548293148) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328519692063703115) (lf 1157559254183215118) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 132507057627309) (lf 90170288537626) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716797751741530148) (lf 9298059819944828796958) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 185823505580115) (lf 16510099574) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923153974) (lf 8781596025174830497828) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 1116985074618007587) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 8043708253324154880046) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 1062924286098489352) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 137455463252086) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270367) (lf 9150512881256066826256) (lf 270367) (lf 270367)) (node (lf 1056831) (lf 9372026965513663807564) (lf 1056831) (lf 1056831)) (node (lf 14966972575) (lf 9530064910) (lf 14966972575) (lf 14966972575)) (lf 3211543))) (node (node (node (lf 24740152582155) (lf 3227975) (lf 24740152582155) (lf 24740152582155)) (node (lf 11142328850567662002190) (lf 9371864809538799108124) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130306960629901) (lf 1125988427595989014) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438094895) (lf 137449289236506) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 9371909846634584522782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449557) (lf 129753177489482) (lf 16443449557) (lf 16443449557)) (node (lf 8121147481) (lf 7748434242956652068902) (lf 8121147481) (lf 8121147481))) (node (node (lf 120407060603019) (lf 1144024264971190307) (lf 120407060603019) (lf 120407060603019)) (node (lf 138001260109979) (lf 7896107283534492270646) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 7748380185467472363532) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824383) (lf 9076743949046417866822) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413531813) (lf 7822131139562495524888) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 9150666044325327929434) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 9002902898769591320590) (lf 1810641) (lf 1810641)) (lf 3326235))) (node (node (node (lf 86321394720901) (lf 3195219) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 6862945487022662680606) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929432590) (lf 91270270238758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210993) (lf 9076870025646728658970) (lf 7584210993) (lf 7584210993))) (node (node (lf 116560313385092) (lf 3416479) (lf 116560313385092) (lf 116560313385092)) (node (lf 135802102669463) (lf 9371765736944066543656) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 6567680476157833232392) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732002907) (lf 129754318340146) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 10537361549) (lf 7822104113566684741648) (lf 10537361549) (lf 10537361549)) (node (lf 12685107357) (lf 9298239977124063477814) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 6124994650483552600078) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847))) (node (node (lf 12282355879) (lf 6198817663272125448220) (lf 12282355879) (lf 12282355879)) (node (lf 179225630408775) (lf 10805641224) (lf 179225630408775) (lf 179225630408775)) (node (lf 1630375) (lf 9076491721079005593622) (lf 1630375) (lf 1630375)) (lf 3326245))))) (node (node (node (node (node (lf 17314365450) (lf 3309863) (lf 17314365450) (lf 17314365450)) (node (lf 2751782949) (lf 6862900449926877265948) (lf 2751782949) (lf 2751782949)) (node (lf 117661570236615) (lf 88519813447688) (lf 117661570236615) (lf 117661570236615)) (node (lf 8120770601) (lf 9002749780780306956310) (lf 8120770601) (lf 8120770601))) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 1125991177113255974) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011731837136) (lf 91270471270436) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 9371846801737359360040) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 9076437670186895654920) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243499579) (lf 13288161350) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12684861581) (lf 7600761199080276983824) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 8043699252721969889338) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 8707538820807587446798) (lf 14832853197) (lf 14832853197)) (lf 3293443))) (node (node (node (lf 1188989886728962057) (lf 3277107) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 828755251310133384) (lf 9297933718055750565916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118761216090248) (lf 1107974028415385612) (lf 118761216090248) (lf 118761216090248)) (node (lf 59930564993069) (lf 7748524306153106620438) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593105864873598986) (lf 3195235) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 102816619602099) (lf 7600896314765679738910) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 17248698450) (lf 14027448465) (lf 14027448465)) (node (lf 138555110105300) (lf 9076599815166644076580) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1253401) (lf 711654505380560924) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 7600878309163263246382) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 129751499767816) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019261) (lf 135254024044626) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122606218076311) (lf 8043564121643404345360) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 9371864833728054919240) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 9002749776382260445198) (lf 8523604047) (lf 8523604047)) (lf 3293453))) (node (node (node (lf 1006739467) (lf 3506497) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 7600896313666168111132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1157515274254319638) (lf 1679437) (lf 1679437)) (node (lf 138554371571884) (lf 8781397861293667696666) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058227) (lf 8043708244528061857822) (lf 12685058227) (lf 12685058227)) (node (lf 14631485651) (lf 17249026170) (lf 14631485651) (lf 14631485651)) (node (lf 140204444672183) (lf 9076870031144286797860) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 32437673615371) (lf 1116988373152940067) (lf 32437673615371) (lf 32437673615371)) (node (lf 67624059232283) (lf 9371900848231422787630) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 78074720927756) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663423) (lf 1125997771565383730) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319069) (lf 6862891440528599253016) (lf 1319069) (lf 1319069)) (node (lf 1056825) (lf 9371927887421373104206) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 135249460641806) (lf 761945) (lf 761945)) (lf 3375385))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 8043735265026314502172) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137707148) (lf 88521021407258) (lf 129757137707148) (lf 129757137707148)) (node (lf 16175194319) (lf 8707755000186771390490) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295474329) (lf 3408249) (lf 14295474329) (lf 14295474329)) (node (lf 30239992635415) (lf 9372026940224896368670) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 1157555961956515948) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554777) (lf 1071947978161864742) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073868939) (lf 1117010363385823267) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124077) (lf 9371864823832450269238) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356763) (lf 129751768203276) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056895) (lf 9076897071433748742214) (lf 1056895) (lf 1056895))) (node (node (lf 94569275629700) (lf 7895981166252251250712) (lf 94569275629700) (lf 94569275629700)) (node (lf 2105505) (lf 9372081028500401651824) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 1107963581578166286) (lf 1777825) (lf 1777825)) (lf 3490077)))) (node (node (node (node (lf 1122437) (lf 3424553) (lf 1122437) (lf 1122437)) (node (lf 2751766537) (lf 7822131141761518780444) (lf 2751766537) (lf 2751766537)) (node (lf 4899528713) (lf 1125988426656464904) (lf 4899528713) (lf 4899528713)) (node (lf 197920146653224) (lf 8781397859094644441110) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 7527046286980976582794) (lf 3539287) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686313) (lf 8855220868584682405918) (lf 11879686313) (lf 11879686313)) (node (lf 1071978770998018190) (lf 17248436274) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011597390000) (lf 9076545771971115532324) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10256777044239291973655) (lf 3506559) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 135801968320663) (lf 9371900844932887904296) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 8781343808202534502408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946297033705294348346) (lf 134153707094086) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 34636696870935) (lf 7379409277394614468624) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 8043735281518988918842) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 9224047654872394416142) (lf 16980353237) (lf 16980353237)) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 3424565) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979623499) (lf 1157516373229092878) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792233005) (lf 1125982378402594838) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 3342691) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12483739827) (lf 8855274911780210950174) (lf 12483739827) (lf 12483739827)) (node (lf 16174948553) (lf 15972810785) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 9002902910864219226148) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10268893321) (lf 900806791724818462) (lf 10268893321) (lf 10268893321)) (node (lf 12416639157) (lf 9297996778346138517550) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 137448081276936) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 135255768875116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218043535) (lf 9371765723749927010320) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 9371873840927309676616) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 6567788565847425204238) (lf 14967070927) (lf 14967070927)) (lf 3375377))) (node (node (node (lf 5033287691) (lf 3195205) (lf 5033287691) (lf 5033287691)) (node (lf 61026184060943) (lf 8855274910680699322396) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996941) (lf 17248206870) (lf 5167996941) (lf 5167996941)) (node (lf 62129856929871) (lf 108861986488346) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114908697059469) (lf 3506545) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154611) (lf 9371873817837565493278) (lf 16443154611) (lf 16443154611)) (node (lf 7852433491) (lf 1107983375673507890) (lf 7852433491) (lf 7852433491)) (node (lf 17114783959) (lf 11140677670) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404368998033204142090) (lf 900819985864507427) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11585104751533025091610) (lf 9372080992216517935150) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694859) (lf 6125012663782550487052) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 9003074055346641010738) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 319523) (lf 6198817661073102192664) (lf 319523) (lf 319523)) (node (lf 1564849) (lf 9372081009808703979598) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 7748434229762512535566) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073))) (node (node (node (lf 9887797121271134789642) (lf 3391821) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8781505959783715618958) (lf 9371909845535072895004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 11007172644) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718415) (lf 9224263834251578359834) (lf 17114718415) (lf 17114718415))) (node (node (lf 12147990661) (lf 3187075) (lf 12147990661) (lf 12147990661)) (node (lf 65424633159703) (lf 8855220874082240544808) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907479) (lf 1126030759531855982) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302812229816) (lf 8781596026274342125606) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983818403978) (lf 1144046255204073507) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094074909) (lf 9371873831031705026614) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967399051418) (lf 137448349712396) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105599) (lf 1108016358136594506) (lf 2105599) (lf 2105599))) (node (node (lf 30239724216359) (lf 9371765728147973521432) (lf 30239724216359) (lf 30239724216359)) (node (lf 21743894600) (lf 137449759055994) (lf 21743894600) (lf 21743894600)) (node (lf 876579) (lf 9003083042754686468110) (lf 876579) (lf 876579)) (lf 3490079)))) (node (node (node (node (lf 1351813) (lf 3522861) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 9150296715071022415900) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286921) (lf 9395511308) (lf 5973286921) (lf 5973286921)) (node (lf 8255299691) (lf 115458787917846) (lf 8255299691) (lf 8255299691))) (node (node (lf 43431850270731) (lf 3375457) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686377) (lf 6863008537417445982238) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 17248600134) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 115459727441956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171548823) (lf 756683904920084496) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 9372080988917983051816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 738665110645800968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139654890217690) (lf 15838576714) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 52231030431771) (lf 9297870661063897497616) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 9298140900131284402234) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 9224065669270903930894) (lf 16980353181) (lf 16980353181)) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3359035) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577765) (lf 8043591149838238384156) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033081278475) (lf 801729253887852558) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845393964) (lf 9076870023447705403414) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 7600959365160463040542) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 16375619700) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 1107975676206071844) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416393353) (lf 1144001175226703902) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 9150485876150976970798) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 8781541966586139164680) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180253) (lf 137454926381166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627843104910) (lf 7600977371862391160848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516157) (lf 9372081006510169096264) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 9002758783581515202574) (lf 17114587351) (lf 17114587351)) (lf 3490065))) (node (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 7896107269240841109532) (lf 61027123585039) (lf 61027123585039)) (node (lf 7315496973) (lf 1071945232067444758) (lf 7315496973) (lf 7315496973)) (node (lf 69826438324303) (lf 130852219371546) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697043081) (lf 3309941) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058213) (lf 8043744273325080887326) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 1071965573770756166) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 134151559610406) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87421711769739) (lf 927851479636181027) (lf 87421711769739) (lf 87421711769739)) (node (lf 105015911276699) (lf 9372026952319524274228) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961290) (lf 90169349013516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578889951) (lf 9224471013028577312818) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1315075283132653602) (lf 6862900447727854010392) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548465) (lf 9372026971011221946454) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9076599803072016171022) (lf 2105567) (lf 2105567)) (lf 3244315))) (node (node (node (lf 95118293049483) (lf 3359055) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 9371927859933582409756) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 11141390374) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788145326) (lf 8781713113267584204826) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 98966516727940) (lf 3309947) (lf 98966516727940) (lf 98966516727940)) (node (lf 101717107957911) (lf 8855256902879259574312) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 9224002615577585745928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979499) (lf 108863597101106) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 51129237069837) (lf 6641512492847125954576) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 9298122883533751631926) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 1071933684510703628) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 9076870056433054236754) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 9371864807339775852568) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 639585922534457352) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958055) (lf 6567734527049943171094) (lf 1958055) (lf 1958055)) (lf 3227941)))) (node (node (node (node (lf 40134926082057) (lf 3506479) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 7895963154052764991516) (lf 101716168319113) (lf 101716168319113)) (node (lf 972891882211819656) (lf 1157554856002420748) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289668611578937106466) (lf 8043600158137004769310) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7583965201) (lf 2105418) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 135250937036836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117658348617879) (lf 1080943082922598416) (lf 117658348617879) (lf 117658348617879)) (node (lf 3825655833) (lf 7527172396562072010796) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 97865662087176) (lf 5973401625) (lf 5973401625)) (node (lf 139654822838458) (lf 16778215498) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 86441664369572614550798358) (lf 7600833256674315042832) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 7600977402648716738632) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 738668409180684302) (lf 6376087583) (lf 6376087583)) (lf 3293449))) (node (node (node (lf 900812294115631236) (lf 3375425) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739076749) (lf 8043600157037493141532) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175256455500821782538) (lf 1107974028549603342) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 139104127393965) (lf 7305649328194964455450) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 3342701) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136868) (lf 7600977379558972555294) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 185823505596499) (lf 17248993398) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684412239320891446) (lf 9076743930354720194596) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 900815587817930787) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 8855364992568851546158) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1071931485487448072) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 9002902918560800620594) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270365) (lf 9298086833846011674640) (lf 270365) (lf 270365)) (node (lf 499769) (lf 9372062994310682837068) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 115458251046926) (lf 17114587295) (lf 17114587295)) (lf 3227927))) (node (node (node (lf 42332338626571) (lf 3260743) (lf 42332338626571) (lf 42332338626571)) (node (lf 97318524477583) (lf 7896134290838605381660) (lf 97318524477583) (lf 97318524477583)) (node (lf 129757137731789) (lf 10335035418) (lf 129757137731789) (lf 129757137731789)) (node (lf 13503584177088541573198) (lf 7305712378589747757082) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7674638256168252850312) (lf 3277175) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 8855419026968287068190) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 141303216980042) (lf 16443482325) (lf 16443482325)) (node (lf 8121147449) (lf 8781451911086266007590) (lf 8121147449) (lf 8121147449))) (node (node (lf 120409073885339) (lf 1080977167783411747) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 8855337975369133785142) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733439131) (lf 97865930522636) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099733975230) (lf 9224317901636362715206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552453) (lf 8043492068447412797464) (lf 95119098552453) (lf 95119098552453)) (node (lf 1515681) (lf 9372026973210245202010) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 9076689875064563744782) (lf 2105565) (lf 2105565)) (lf 3375389))) (node (node (node (lf 95118293082253) (lf 3227987) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 8043537107742221467678) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 945847192018108454) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 9224443978236673507354) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 116560313417860) (lf 3441021) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015642841255) (lf 8043618178033072422952) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 7305550239107557474312) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732002875) (lf 130853829984306) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 12684861595) (lf 8043465042451602014224) (lf 12684861595) (lf 12684861595)) (node (lf 16980091067) (lf 9372026953419035902006) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 82472901722126) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 9076897093423981297774) (lf 3227907) (lf 3227907))) (node (node (lf 100067236446375) (lf 6346391615862070296604) (lf 100067236446375) (lf 100067236446375)) (node (lf 179226167279687) (lf 9127862280) (lf 179226167279687) (lf 179226167279687)) (node (lf 135255903748262) (lf 9224065673668950442006) (lf 135255903748262) (lf 135255903748262)) (lf 3162407))))) (node (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 7379409283991684235292) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1157554855733985288) (lf 1646665) (lf 1646665)) (node (lf 197920146980936) (lf 9076536757075279380502) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702697) (lf 7379481342685233922078) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416623758) (lf 11945787425) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153054011731837104) (lf 747687703063347236) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 9371864816135868874792) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 82472499068936) (lf 122609976533143) (lf 122609976533143)) (node (lf 67627146502203) (lf 115462009143366) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8117414157133615939724) (lf 8043483056850111528976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 8043708259921224646714) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 8781325797102559870990) (lf 16980353243) (lf 16980353243)) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 3309875) (lf 84122371432581) (lf 84122371432581)) (node (lf 828759099802173576) (lf 6862972507520915324956) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 50033081294923) (lf 725162012908371982) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 8781541974282720559126) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87420906365067) (lf 3228003) (lf 87420906365067) (lf 87420906365067)) (node (lf 102266796671155) (lf 7822257243650597011486) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 15838576673) (lf 14027432137) (lf 14027432137)) (node (lf 138555110105268) (lf 891802891139465252) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 10330573028833030774806) (lf 1080949679992365084) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 3825541145) (lf 9297978763947629002798) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 130851011411976) (lf 5973286937) (lf 5973286937)) (node (lf 68727731888189) (lf 137453047332946) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 105014032031887) (lf 8855220860888101011472) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 7896134315027861192776) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 9076536752677232869390) (lf 6375989279) (lf 6375989279)) (lf 3326221))) (node (node (node (lf 1812045835) (lf 3522881) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 5436448843) (lf 1157516373765963798) (lf 5436448843) (lf 5436448843)) (node (lf 1135039063399170220) (lf 9076545766473557393434) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 3408241) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702859460787) (lf 8855364983772758523934) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 891810593559330866) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 9224443983734231646244) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029859659787) (lf 1144009971319816227) (lf 50029859659787) (lf 50029859659787)) (node (lf 34638576115739) (lf 9371927869829187059758) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 82472767504396) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975227999) (lf 8781596032871411892274) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1319065) (lf 7526974227183351070744) (lf 1319065) (lf 1319065)) (node (lf 96718788214909369626001440) (lf 9150666037728258162766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 137448483930126) (lf 761937) (lf 761937)) (lf 3408153))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969049742) (lf 8043744272225569259548) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062970472298815628) (lf 1157559254988521498) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140203907735759) (lf 8781541976481743814682) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147957893) (lf 3449251) (lf 12147957893) (lf 12147957893)) (node (lf 65424633258023) (lf 9372080983420424912926) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 1157559260491448428) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 1098969576328740902) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 837756402579759242) (lf 1144031961552699427) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094124061) (lf 7896134305132256542774) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 130851279847436) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 1108000964973576266) (lf 1056893) (lf 1056893))) (node (node (lf 98967322140804) (lf 7600842268271616311320) (lf 98967322140804) (lf 98967322140804)) (node (lf 9445588753034933305504) (lf 9372081032898448162936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 1125977980356083726) (lf 2105553) (lf 2105553)) (lf 3359007)))) (node (node (node (node (lf 11074084997) (lf 3391789) (lf 11074084997) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 7895918118056491204636) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120453641) (lf 725157614727577612) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 97866601611286) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 13288128545) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 97867541135396) (lf 2007157) (lf 2007157))) (node (node (lf 1252047979033067543) (lf 3539327) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 9150548923247225389096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 9224065665972369047560) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946306040904549089338) (lf 135253218738246) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882915351) (lf 7526983229984559317008) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 8043744288718243676218) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 6125012664882062114830) (lf 14832803997) (lf 14832803997)) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 3506485) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865974057410572) (lf 8043564128240474112028) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 50032947060747) (lf 9529729038) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429788193594314408012) (lf 8781596017478249103382) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786698) (lf 3178857) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1482805) (lf 9150422816960100646942) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 15973228654) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 9076689887159191650340) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 927828389891694622) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 9371783754641110941742) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 7305712368694143107080) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 137454792163436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7010483411371519295630) (lf 8043618164838932889616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 9298122893429356281928) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 747675608435441678) (lf 17114587355) (lf 17114587355)) (lf 3408145))) (node (node (node (lf 5033385995) (lf 3227973) (lf 5033385995) (lf 5033385995)) (node (lf 34637770711055) (lf 9150422815860589019164) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 1157522970835828758) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574799) (lf 10335371290) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 3539313) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622757) (lf 7896161313535881281566) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230546) (lf 1157560356110778418) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17114783927) (lf 115459861659686) (lf 17114783927) (lf 17114783927))) (node (node (lf 85232590957989897477251082) (lf 1080963973643681827) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399648923) (lf 9371765743541136310324) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 84671790792716) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 9003083062545895768114) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 417827) (lf 6346391613663047041048) (lf 417827) (lf 417827)) (node (lf 1564833) (lf 9298122900026426048596) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 8707664921597154050062) (lf 1827037) (lf 1827037)) (lf 3522841))) (node (node (node (lf 86321394720907) (lf 3457357) (lf 86321394720907) (lf 86321394720907)) (node (lf 1450033) (lf 8855419025868775440412) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 11006910500) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718383) (lf 1062934181703139354) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295474309) (lf 3219847) (lf 14295474309) (lf 14295474309)) (node (lf 93694038668630720082395158) (lf 9150368779262130241576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1157562559563251828) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 8781713119864653971494) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 981886983952621706) (lf 1144050653250650147) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107765) (lf 9298113876334496874550) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 7305712370893166362636) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 1108019656671526986) (lf 2105597) (lf 2105597))) (node (node (lf 1324083581899038754) (lf 8043618169236979400728) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 21743960136) (lf 1157502079175065608) (lf 21743960136) (lf 21743960136)) (node (lf 23757406242) (lf 9224443971639603740686) (lf 23757406242) (lf 23757406242)) (lf 3522847)))) (node (node (node (node (lf 1122313) (lf 3359023) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 9297870667660967264284) (lf 97318121824393) (lf 97318121824393)) (node (lf 598025) (lf 10805673996) (lf 598025) (lf 598025)) (node (lf 7449960523) (lf 129752439291926) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603766799) (lf 3408225) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 7379517371482252951582) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 606241) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768820) (lf 129753378816036) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118209782161559) (lf 783705503086960656) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 8781388844198808289288) (lf 5973401685) (lf 5973401685)) (node (lf 139654890217658) (lf 15972810826) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 34636696838159) (lf 7379454313390888255504) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 9371927876426256826426) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 6125057700878335901710) (lf 6376087639) (lf 6376087639)) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 3391803) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 6863008536317934354460) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829174300683) (lf 891801246435426318) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091597) (lf 9224443976037650251798) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 3457387) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299827) (lf 7896107270340352737310) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157846528083) (lf 17248977012) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 1125990074983989284) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563877001) (lf 900812289282998307) (lf 14563877001) (lf 14563877001)) (node (lf 12416622745) (lf 7600977388355065577518) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9002902895471056437256) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527069) (lf 135256305746036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516153) (lf 9371900864724097204300) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 97866064740366) (lf 14967038111) (lf 14967038111)) (lf 3522833))) (node (node (node (lf 84671925944459) (lf 3162439) (lf 84671925944459) (lf 84671925944459)) (node (lf 11142112670088899641358) (lf 8043681221830785957916) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114947084) (lf 1157559254720086038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 134150754304026) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114910844559497) (lf 3162487) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443220149) (lf 8855401012569777553438) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 1157555959406379078) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 135251071254566) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 1080973869248479267) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610995) (lf 7896044233139708969014) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584825608357357961242) (lf 7305649320498383061004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889919) (lf 1071965570347909190) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1315079681179164706) (lf 7379409281792660979736) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548449) (lf 9372062999808240975958) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 9224173755661961019406) (lf 1826977) (lf 1826977)) (lf 3277083))) (node (node (node (lf 112710479093899) (lf 3457359) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703087) (lf 9372026939125384740892) (lf 7583703087) (lf 7583703087)) (node (lf 61028197523471) (lf 17248337958) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 9224434971037418749978) (lf 1974385) (lf 1974385))) (node (node (lf 116558702772356) (lf 3375485) (lf 116558702772356) (lf 116558702772356)) (node (lf 135802102669491) (lf 9150404808059149271080) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 5534662808028219293704) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 11945984050) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478164998020239958042) (lf 7526956208386795044880) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107381) (lf 9371909859828724056118) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1125976880844455948) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 9224444009022999085138) (lf 3187075) (lf 3187075))) (node (node (lf 11745435815) (lf 9372026936926361485336) (lf 11745435815) (lf 11745435815)) (node (lf 1468220762757857351) (lf 725162012505718792) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023623) (lf 7305604289999667413014) (lf 2023623) (lf 2023623)) (lf 3260709)))) (node (node (node (node (lf 1188972293469110281) (lf 3162419) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 6789194545579406164104) (lf 8043537106642709839900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114362699792520) (lf 1157555955514064908) (lf 114362699792520) (lf 114362699792520)) (node (lf 68727060930667) (lf 137449020801046) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961448981879765196810) (lf 3514795) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1378131176279400482) (lf 9297978755151535980574) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027448525) (lf 14093533217) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 137449960325156) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959230615) (lf 1116971880478433296) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639543) (lf 9371864818334892130348) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 108860778528776) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 129756465823826) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550765582) (lf 7379481334988652527632) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8855355999663247949896) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 7748371179367729233934) (lf 6376054863) (lf 6376054863)) (lf 3326217))) (node (node (node (lf 900812294652502148) (lf 3408193) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 9297978754052024352796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175328513094859710474) (lf 1107963582316724238) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 138554573168844) (lf 91269800181786) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 26939175837705) (lf 3244399) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 8043699237328807100446) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410953392339) (lf 16778215457) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537855774774) (lf 9224317882944665042980) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 927837185984806947) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 9150512897748741242926) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 1107960283043282952) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872510601273245884) (lf 945853783786209330) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270361) (lf 9372026932528314974224) (lf 270361) (lf 270361)) (node (lf 499761) (lf 9372081008709192351820) (lf 499761) (lf 499761)) (node (lf 778333) (lf 129751902421006) (lf 778333) (lf 778333)) (lf 3277079))) (node (node (node (lf 42334217674763) (lf 3293511) (lf 42334217674763) (lf 42334217674763)) (node (lf 131403519221927) (lf 8043708243428550230044) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960239378572) (lf 10805788698) (lf 120960239378572) (lf 120960239378572)) (node (lf 13503521126143666798638) (lf 8781451904489196240922) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7674638256168252833928) (lf 3309943) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772796967) (lf 9150566932148176764958) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716114) (lf 141303619682378) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121131097) (lf 891803990651093030) (lf 8121131097) (lf 8121131097))) (node (node (lf 102815008776331) (lf 1117005965339246627) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126004373065261234) (lf 9150485880549023481910) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138003542139035) (lf 108861046964236) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099197104318) (lf 9076861042636729712710) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517145063557) (lf 9150296712871999160344) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105529) (lf 9298276025712291807322) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 945833992576909326) (lf 1810593) (lf 1810593)) (lf 3391773))) (node (node (node (lf 112710479126669) (lf 3277139) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 6862963501421172195358) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 1157554857747251238) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107217) (lf 9076897047244492931098) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 7527172394363048755240) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 639585918843469832) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 134152364916786) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14832345243) (lf 5829873768000938803216) (lf 14832345243) (lf 14832345243)) (node (lf 12685058221) (lf 9372062982216054931510) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 6567716508253387145230) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 9224471046013926146158) (lf 3252619) (lf 3252619))) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 801729253485199368) (lf 179226167328839) (lf 179226167328839)) (node (lf 8121098313) (lf 90170020102166) (lf 8121098313) (lf 8121098313)) (lf 3211559))))) (node (node (node (node (node (lf 1130628) (lf 3375401) (lf 1130628) (lf 1130628)) (node (lf 3825541159) (lf 7526983236581629083676) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1157559253780561928) (lf 5436416071) (lf 5436416071)) (node (lf 197920146980904) (lf 91269531746326) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200782) (lf 11946696754) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9445818464107209818288) (lf 7748380198661611896868) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1252030385236410391) (lf 3441023) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 105015642742935) (lf 8855364989270316662824) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 6125012661583527231496) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946306041455445885018) (lf 129755660517446) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 9298086856935755857978) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 9002686725987477143566) (lf 14832853149) (lf 14832853149)) (lf 3326211))) (node (node (node (lf 92918464454789) (lf 3326259) (lf 92918464454789) (lf 92918464454789)) (node (lf 828759099802157192) (lf 7527055294175667142684) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 58829174317131) (lf 738678859104550926) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930605) (lf 945838390623420438) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 3260771) (lf 96217938927759) (lf 96217938927759)) (node (lf 12215287987) (lf 7896044219945569435678) (lf 12215287987) (lf 12215287987)) (node (lf 16174948557) (lf 15839010924) (lf 16174948557) (lf 16174948557)) (node (lf 136355885252788) (lf 7748524313849688014884) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 84628054252200188107210760) (lf 783713199668355102) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 9371765740242601426990) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 134149546344456) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 130857722298476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218076303) (lf 7600878292670588829712) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 8855365006862502707272) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 9224110705267177717774) (lf 8523603999) (lf 8523603999)) (lf 3211535))) (node (node (node (lf 5033271307) (lf 3547567) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 7896044218846057807900) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241755211) (lf 10066599958) (lf 6241755211) (lf 6241755211)) (node (lf 1957999) (lf 9224119719063502241818) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170917) (lf 9150512888952648220702) (lf 12148170917) (lf 12148170917)) (node (lf 5973385299) (lf 97867340005426) (lf 5973385299) (lf 5973385299)) (node (lf 16712130743) (lf 97867675353126) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738740763) (lf 963869282075574307) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450011) (lf 9150666020136072118318) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195851) (lf 6567716507153875517452) (lf 67626341195851) (lf 67626341195851)) (node (lf 115457138711704186634747998) (lf 9224317890641246437426) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319057) (lf 8043483061248158040088) (lf 1319057) (lf 1319057)) (node (lf 1564861) (lf 9298239990318203011150) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 7305712371992677990414) (lf 729169) (lf 729169)) (lf 3424537))) (node (node (node (lf 9887797112474236461066) (lf 3293515) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071961176731410598) (lf 8855401011470265925660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 1107974029354909722) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 9002902905366661087258) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295441541) (lf 3506553) (lf 14295441541) (lf 14295441541)) (node (lf 65424633258007) (lf 7379481348182792060968) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 1157560360003092588) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 1107976775717699622) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 981871590655615114) (lf 1144034160575987747) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107771) (lf 8855364996966898057270) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967399051474) (lf 134149814779916) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056889) (lf 1071986461069115466) (lf 1056889) (lf 1056889))) (node (node (lf 98967590576260) (lf 7379517368183718068248) (lf 98967590576260) (lf 98967590576260)) (node (lf 5704884297) (lf 88520082333708) (lf 5704884297) (lf 5704884297)) (node (lf 1712289) (lf 8781713106670514438158) (lf 1712289) (lf 1712289)) (lf 3408159)))) (node (node (node (node (lf 1155205) (lf 3457325) (lf 1155205) (lf 1155205)) (node (lf 97318121824421) (lf 8043492070646436053020) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 725162012774154252) (lf 4899528713) (lf 4899528713)) (node (lf 8255283307) (lf 108861718052886) (lf 8255283307) (lf 8255283307))) (node (node (lf 7527046286980976582788) (lf 3391835) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 13288874054) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 108862657576996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1252047979033116695) (lf 684626310546522128) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651925158) (lf 9371909852132142661672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 90169080578056) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 137452242026566) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870927) (lf 7600770206279531741200) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 8855419042361449857082) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 84671925010446) (lf 16980353229) (lf 16980353229)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307602444) (lf 9297942725255005323292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 58829040082955) (lf 10805690382) (lf 58829040082955) (lf 58829040082955)) (node (lf 13429788193594314407980) (lf 8781713111068560949270) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 3211625) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339638579237) (lf 9297996769550045495326) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 17248927854) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 945846087204814884) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14563877015) (lf 1080950779503992862) (lf 14563877015) (lf 14563877015)) (node (lf 12416639129) (lf 7600959373956556062766) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 801715505429102600) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 134156391448686) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191075032088930599054) (lf 7527172381168909221904) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 9372026963314640552008) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 7748380186566983991310) (lf 14967070879) (lf 14967070879)) (lf 3440913))) (node (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 61027123585063) (lf 9297996768450533867548) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448781) (lf 88520752971798) (lf 5436448781) (lf 5436448781)) (node (lf 69826572574767) (lf 115459056353306) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059465) (lf 3178869) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025317) (lf 8043735266125826129950) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 108862456283206) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 129753513033766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404369013426366930954) (lf 1116992771199516707) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 138001394393267) (lf 8043618184630142189620) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694811) (lf 8781343810401557757964) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 9076870038840868192306) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351717) (lf 6420178589958019465240) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 9372026969911710318676) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 8781451897892126474254) (lf 1827033) (lf 1827033)) (lf 3162395))) (node (node (node (lf 95117487743115) (lf 3490125) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 9150566931048665137180) (lf 3288719405) (lf 3288719405)) (node (lf 61029271330891) (lf 1157554857613033508) (lf 61029271330891) (lf 61029271330891)) (node (lf 16040714415) (lf 1125984577425850394) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295670941) (lf 3244411) (lf 14295670941) (lf 14295670941)) (node (lf 93696104730989123407757334) (lf 7379517376979811090472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 76974940848136) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410180837560) (lf 9003083055948826001446) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 8855401025763917086774) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 9002812825677532119052) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 8781713144053909782610) (lf 2105593) (lf 2105593))) (node (node (lf 1324087979945549858) (lf 7527172385566955733016) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 21743960140) (lf 639585916092006408) (lf 21743960140) (lf 21743960140)) (node (lf 2023663) (lf 9076897040647423164430) (lf 2023663) (lf 2023663)) (lf 3178789)))) (node (node (node (node (lf 22541666230281) (lf 3440943) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 9371657643955939688476) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 17248124940) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255266891) (lf 130851950936086) (lf 8255266891) (lf 8255266891))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 7600878300367170224158) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1318986) (lf 5436448785) (lf 5436448785)) (node (lf 1675405039931916340) (lf 130852890460196) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118209782210711) (lf 900799095143424016) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 9371765739143089799212) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 91268592222216) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663316666) (lf 16375513162) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431759) (lf 7527028265980833103888) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341879) (lf 9372026955618059157562) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 90169483231246) (lf 6376087631) (lf 6376087631)) (lf 3178761))) (node (node (node (lf 756688309946753156) (lf 3473723) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 103915460010125) (lf 7822239228152575868956) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979607051) (lf 88520216100878) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091565) (lf 9224470997635414523926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898509) (lf 3178861) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 8043681222930297585694) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 16509747233) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537923154006) (lf 8707809048879858073636) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7969822190145161576584) (lf 963862685005709347) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622837) (lf 8855355985369596788782) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 9076689871766028861448) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345131196) (lf 137455329034356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 9150566957436944203852) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 108861181181966) (lf 17114587343) (lf 17114587343)) (lf 3162391))) (node (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 8043699236229295472668) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130306155323533) (lf 1157560354231730198) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076637231) (lf 135250265948186) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7674566190327676371080) (lf 3211639) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443154597) (lf 9298122870339612098590) (lf 16443154597) (lf 16443154597)) (node (lf 16443416787) (lf 1126008769299300422) (lf 16443416787) (lf 16443416787)) (node (lf 8121147509) (lf 137450094542886) (lf 8121147509) (lf 8121147509))) (node (node (lf 102814874558603) (lf 1117002666804314147) (lf 102814874558603) (lf 102814874558603)) (node (lf 138001528610971) (lf 8043618185729653817398) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 91268860657676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578824415) (lf 1107994367903744070) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1315079681447600162) (lf 7600770210677578252312) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 891790796511559694) (lf 1810649) (lf 1810649)) (lf 3293467))) (node (node (node (lf 112711552835723) (lf 3162451) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288703017) (lf 9372080982320913285148) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 1157522971909570598) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211053) (lf 9003083049351756234778) (lf 7584211053) (lf 7584211053))) (node (node (lf 116560313417880) (lf 3391869) (lf 116560313417880) (lf 116560313417880)) (node (lf 101717107859607) (lf 9297978760649094119464) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 78074452492296) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 115460666966066) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164998020239958028) (lf 7600743184681767469072) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 9150666024534118629430) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 9224443970540092112908) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 9224480037820018114642) (lf 3195139) (lf 3195139))) (node (node (lf 12282306727) (lf 9372080980121890029592) (lf 12282306727) (lf 12282306727)) (node (lf 1468220762757857351) (lf 9127075848) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023591) (lf 8781343815899115896854) (lf 2023591) (lf 2023591)) (lf 3309861)))) (node (node (node (node (lf 1188989885655154697) (lf 3195187) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 828759099802173604) (lf 6862963500321660567580) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118760746303624) (lf 1098966829160628236) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792478797) (lf 801723202010497046) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593097067841052682) (lf 3539297) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1378133375302656034) (lf 7379535385880762466334) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14027448521) (lf 14094180434) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 7748434241857140441124) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963870386419859607) (lf 1116976278524944408) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825639465) (lf 9372026947921477763116) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 9127411720) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 130855977467986) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87421577519247) (lf 7527055287578597376016) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 9150503904843137646664) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 8707601871202370748430) (lf 8523604055) (lf 8523604055)) (lf 3178765))) (node (node (node (lf 900812294652559497) (lf 3440961) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1062952877965025444) (lf 7379535384781250838556) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12175328519691929477130) (lf 1157562552718147598) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 138554573168812) (lf 7305658335394219212826) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 44533509398537) (lf 3285391) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416622771) (lf 9371864810638310735902) (lf 12416622771) (lf 12416622771)) (node (lf 14363033811) (lf 16778535034) (lf 14363033811) (lf 14363033811)) (node (lf 17114800375) (lf 8781713118765142343716) (lf 17114800375) (lf 17114800375))) (node (node (lf 50029725442059) (lf 963865983540641827) (lf 50029725442059) (lf 50029725442059)) (node (lf 1531963) (lf 9298086850338686091310) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 9224470989938833129480) (lf 67626206978123) (lf 67626206978123)) (node (lf 2089087) (lf 1071954575231631410) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 9372080975723843518480) (lf 270353) (lf 270353)) (node (lf 1056829) (lf 9150548944137946316878) (lf 1056829) (lf 1056829)) (node (lf 778329) (lf 130851414065166) (lf 778329) (lf 778329)) (lf 3293463))) (node (node (node (lf 24740957921293) (lf 3342663) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221903) (lf 9298086840443081441308) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756332400780) (lf 10335821850) (lf 129756332400780) (lf 129756332400780)) (node (lf 13503584176538449985582) (lf 9076599809669085937690) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10537345157) (lf 3342711) (lf 10537345157) (lf 10537345157)) (node (lf 31339772698647) (lf 9298140884738121613342) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 135250735710282) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 8781541983078813581350) (lf 8121131065) (lf 8121131065))) (node (node (lf 120407194820747) (lf 1144027563506122787) (lf 120407194820747) (lf 120407194820747)) (node (lf 1126004373065261210) (lf 9298059833138968330294) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356819) (lf 9395847180) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 9003083073541012045894) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413499013) (lf 9297870665461944008728) (lf 99517413499013) (lf 99517413499013)) (node (lf 1450145) (lf 9372081016405773746266) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 1071934784022331406) (lf 1777873) (lf 1777873)) (lf 3440925))) (node (node (node (lf 112711552868493) (lf 3293523) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 7527046288075924013086) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 1157559255793827878) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 9224470999834437779482) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322675) (lf 7600959370658021179432) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804116164807) (lf 8781289765007005958152) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630683) (lf 135251876560946) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 103914386186381) (lf 6420169578360718196752) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 9372080996614564446262) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 7305586271203111387150) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 9224480053213180903534) (lf 3260675) (lf 3260675))) (node (node (lf 26940786663461) (lf 6641539521041959993372) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 891801246032773128) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098281) (lf 7305649325995941199894) (lf 8121098281) (lf 8121098281)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p32800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43b7876b16f62df401685fd16c100b62f285e1005a26ae00a842289d71dbc3b686a288df17e4112402d8bca1784211876b0ee22dec3b78b7d0bfe2be4016876d16fe1d848499095006a00cc4f589ab037a149c24d909f16c615ec3128b1700ae03143d687af0f621ecc3c5878d0f1e1e4443587c71132232c22a81270b9619ec2378b6b1f062dd436984eb19cd2c5e3b5877116f61db45bf8625005a0f841eb8c1b00c6090458b509f8ed61dc45bd876f16fa17fc57c8033135600d44f59095212600b42f285db08ca1dac3b88b7b09361dbc5be8527037a015c84ec0c521371ebc3c687c7025142661fd83ed212f3e9c42a5095864e0ca457c803513d5424e13f828115f200cc4d5509186da1cba847c8f911ed32d63fb8851912221425a6c53b09be130a016c76b0ede2df43b88b7b0eda17942f085ff0bfa2be45b0908f005a1dac3b78b7d0eda1dc45bd85ff15f20f7431f90390ed61dbc5be876d16fe32d45a6402d8ed61dc45bd876f16fa17f45b085ff15f20a9c3b8876d07c20f7431f863d03b2089c016800700ee40fa3e6c7930f99423e31f84190ede1db41f083dd0d4a17e40ec821ea11b00b4003508b85ae1a9265ac691196942262bf8176909317b442488eb1141421e1ac82aa92cf18543a089670bd92f66025843c976f1dc43b78bb70c4a2f62842c05302d9420e3b8876d0c79420625d887d800621f445f877ea0ff0d640b2507d833e059a3cbc8eb0f2d400e7ed81f0900b201480183faa0f7014c00350798b0e05640c25077874605740d94a23a0ee0d9c1b18a22a0ef287c1b88a4ea0eb129420d5073a0a205da838c3cf0ba606ca0abc157000d41be2e5874b1202224a836c3a7050a07cc132506b8706079a834c1c306f20e7c1f250678132025c4e7506585060902831c051000d41862e985d507c9417e2f88482a0bb162422e468b8ee21a2a82dc9d7012a279282cc83d07892ace33b865c950b2acc04c809715092ace5598095165d413682683c4a0af0764113430d862217dc186505580a20212829c793113d3f4e13285f304d11ee67e987b8a0a3172c3ee88f91129413e47c880c91371e4444d85ca90df2274437504d907624064818900a0971f44824c8ed0f711f4e46c87d2a08f05bc079504586aa410e17d82aaa083277c34889dca07f0a2c1be81d9047940f60e281370bc20f9281dc17705761f7c472882aa07307641be82d8a06f0df414583e4a06b0b340f34c8b9916321c1f2503398e631d41f25031873e0d6a817c21103c940b630a8e830be63a5a815c2c7055140a629a8136a04f0b1c0794137838a04da0d6c1c1074606b2812cff310f523ce44888f2a047028c3d48858a0433e3c43147ff8ffe1ea646c87a8a03f0b1c1534833920620ca80ec5f10bea3cc280dc5f51e051d3e3b1874ea0331d942bf83c502ee20f480bc8f90fb9405611d81e6a01b23e44624fff91b223ba5efc5cb111a240c4494bcb8bea3bca443c903110d21ce4818872916f23ac45b462d8eea22dc3164bc785ae079a5cccfdb03d91ef645185ec8e0b22fc3de46ff8ee21db43b58bcb0c9e2f1a37cc25118611bce3b6876b0de61bec380870517bd1bce3b6876b0de62e5437c8b988de71bfc3798b92973f3ffc1fc485d912221723bdc77b00051df6630877d0bde2e7c65d50078d66180c1fd4b9f8efa1db43b583cf03d20f843b8900d0ce6099438990070bb6174c2b485f120222e7a809cfbf0ff54046027900f801e001a5cfcfb5196a1b5c60b8c9b0ede17942f085db08321174204844b173d40363b6876b0e2614ec80384671936013480488630ef31de442b900b88120fe2804c7710eda110421d8611088618f465450078efa17c4649478580061e0e3c287828f131e244025005900a0ff4801c78910bd1e9e47687a6a00314040904fff90ba22444014ffd8026001a5bbc7710ede18043018b769ff713947fcc3fd1fef12ec7fac85711da21e27f9c8d910c91df63b6876b0efa1c4a7f4c3ef1f8721243ba87738ee6000a453c1cb1f851fe63c487f88f0317b4453878110fa3fa27f8c4cb1fdf12e47f6c3ef1fd73e9c43b4fe9899612e27d0c0031f42075a5b3c6590c9e2d9a7eac1cb1fa93f9e7eb84b890ff224443f4fe580c6306a7f0cfe10bd93f8e2f684b91fc3229c7efc8bf10f93f7600981e69fb717b43fe88ed11453f6625d82a11faf21fc44888249fab09440f84fd391da207a7e8c20303dd3f3e0e582e51f1717b47c582a09f9b18f42218fac9f97004c07d4fc99f1e207a7e3c29d103e1de43fe81ee9f8b0b8c62b4fc385ca0a827e0c8a70bd93efe47587ee9f7b3eec7c585ec9f770adc14f479f91d61e7a7dcc6111f593ede7c888649f6b1dbc3b684d70d453e2e4538823917e208a3beccaf0a761dc43b68f8b0c7a1df430a8c9a8efb110c29d8fb50efa3e764528f9c9f6b21946308c9b009a10fa7c5c1cb1f153ece7d584409f6322444334faf889210fa7c5cf8b18c2326c654804d08923eb621f8fab9f2e21927d4cf9910c53e9e47588489f4b0b2c3524fa383aa000c7d0c7ef11d61dca7cfc04f000d3e760e585ec9f37228c7ccc8ed10ad3e5e3be8f95914a17b27c9c50109853e4646c88a49f1f23b43fe4f8d839631d27c5c60d19513e260e581f09f0f0cfc14dc1cd05353e160e6829c9f0717942f083ff0831) (ReplayFast.packedGroup 6 0x1f143e5880d0f161e440ea85771106239c3f784cd0dc21dd425886ad103a2d4414e4c5788de1a34007876b0ede1dc45f0802f13ea0ca429381bd0eda2f8c07e8125000e1f1403a878b11ef29d42bf837311ed2d463b5876f0ee22f842f085d318ae14345a84baf8ed61dc403885e50bc2108c5d785f916c120fe1e28127107e319647287c696932d248074c2b94ea15fc6378b7b02492d8e41f83c496930f8c0278b6280e3003c00387710eda1dac1f183e1079e013c0288c2b04ca41c45a48ae3012a26f4038806f187f20a432289b5195130ae3b6876b0ee22f8c2ed85d307ae0f3c027805118561df41af856b187e2e5c37e8bda905f06f484e46ab8f8e23943d74523979e03bc5a9402f80ae00bc00787710ed61db45f187610bca176c003804f00a2148c53a81bb0afe0dcc63787e30f2223f440486ab0e5e11bc30d845a90131db43b5877117c61dbc5f0868f0d222f3c0748b528f2b240c41746ab8eda1dac3b88be306e615fc1f1907115c603f43b78be10ec2176c2e983d7079e319461c813d0276063c5ed8b970ad60d6c378877d052e1cac63f88f506021e54016882f063a0bb2017c3e107ba0f5c1e7802f2079148e3b6876b0ee22f8c3b7852317c100be004800707c61db43b5877117c61dbc5f085d3079e013c0da8ae3005e29d4291c0e30d5601d40398bcf1052191458f868f032f18ac672402f83720144027801500ae1db43b5877117c61dbc5f0876107c20f5c1e7857f06e631bc3ee878b101220f42918b1f005e2c441938277078a0e641ca838f169200b45cb8265206207a4151820d03a22d4a017c76b0ede1dc45f08035005e2ebc4de8279032d148e3b6876b0ee22f8c2bf81b900ae31bc3ee878b0f5a013c00a83e107ae0f3c0378077137a20a424b80c504e609f45a48b1104ca084c841823e832f1dc43b5876d17c615fc24c87610a4606ec44a85cb0b422f4c41e87ad06e617841ee80c50182005400c819713ea0f1409b831d022a00b2664c5e50bb6117247bc7610bca176c3ee88f718de1cbc02b861b08c9320644e87ca98fb045409b4c6f86e605da5dac69121212c0e3b8876b160617f45da4b038ee21dac5818bae980b0f841ee905698031dc43b6863e9777172c3d8c7c711ca225a3c7c78f0f611f9648187e49773057c00348d782522dec0bb44eb91da235a237c46f09d52ece1a48f8a960b084c0f2477f8efe000a237c46f0bf22ee42378bb30bea2c125d9c76f0eda422a582c8290ee21db431e8b0496c701448384b05960a2d8a237c5e50bc210642374b7583963f1a5b5c12b023911be414846f2106300400582d701d200f40fe82ad16ea001c4da804118de29660e48fa288df20a43b8876d08de2d8431e85e10bca106c5b5876f0eda0f841ee8a592116089a5b0c41516c12dae3b8876d0ed62ecc3128bae960b2dac4dac7710eda1dac4da8b0517c52ee63b7876d1f492d8e6648ce707ba0f3c63e446f9052420c2374a598bca178421187710ede1dac5b18a58976b180c588446f87c20f7423785e50bc2108c3b7876d0ed62afc5b1862517632f945d1c5fd17652d8e2f285e108461dbc3b58c05082a2ec4581c5ff16051aae3b7876d01c603843554b518d662f4a58ec76f0eda1a9407786a2960b18a459049b58ee21dac4da4abf8ee21dbc3b58a5997c22c443018bae93e733347e28c80936b18943158b1e901b0fbc65a81d48f6b1e4c3da419587c206543b590830eda2ef43b88bb907ae090c4064829832a20a48418b6a9053420c3b5876d177a1dc45dc880d963a189c65443f587ea0dc67cd85ec832b1dbc3b58bbb0ee22ee40ca85ff160906563b5876f17761dc45dc81950bfa2e8a117d00d101906565b18057039e1dac3b68bbd0ee22ee44148015006626d40df8281093603143d6878b101a06545a881d9163a189c1b8822e832b1dac414803513e600cc4da876f17761db45de8691032920a65b180110ed61dbc5dd876d177a20a4348868f16a22ed40ec80ef0bca0f8c1f0808f011a013c06d482996c6004402b81cf0ede1dac5dd876d177a17941f183e1105226d406d804f157e2964046857f06e607645a88323178f06ec81d4abf96c60044841876b0eda2ef43b88bb900f62c743138bc719c920a6841876b0eda2ef43b88bb91052076458e862705ae3392414c7710ed62ee424d8281037e2d8c02b81cf0ede2eec3b68bbd0ec22d441b68323032a27cc15d882910561e2c3c687ad107a1f7c06083c5157e422452c4abf81221dbc3b6876b07c605e407190710d562afc0c78c64832b1dbc3b58bbb0a4e0c8c3b68bbd06da1dc45dc849b050206fc5b18057039e1d842e983e3079e0aec414878b0f5a1f1441e80c1024a0f1404880fd032a06d455f4b63a1060f841eb824116c61dac3b88bb921061db45de8b1d0c4e33945bec2d71fb92d8e3b5876f17761dc45dc85fd174617fc5828fb7136a420c3b68bbd0d221a3c5a88bb503b2077458e8b6316f93ede2f283e307c200cc06e4c7d98fa0c3c172802c914322842f64f838bda3edc21e4c018ede1db43524b7d81de29625bdc7dd11f21f12463c78f118d2dd61f083d716ea077c004824296eb0f841eb800716d6076401d806f04812dae1f083d7047d2d8e0b782290c4e017c0478c1a96c310246004b1787c22be61ee89eb843e08940068006805b)) (q (ReplayFast.packedGroup 6 0xcc2ff8b12806301fc018827f002a11bc3b6876b0ede2f94017876107c20f3c4df81bf0bfe2c4c01a821313ee1b7463f83290a4e04a44178c390f96045444e88cb0b8e19ea36ec76b0eda01fc3b78be5005e17fc589803513ee084c4df81bf006209fc00a876107c20f3c36f86dd025220bc3e587c7113a239446587af0186045433d864704d62d2c1288c74822b015c08a45c78c8e09443c9407f805e1db43b5876f176101f63b5876d0ee900c600a876d0ed61dbc5f2802f07c617941f085c70b8a126c24a89bf177a0364019803100fe01f402b8b1313ee2c8453b832706de1fba3d9c5e50bc2106213fc02f0eda1dac13f8281162600cc4df479384d62d2a3c8c8cb0f1b22743d9478b8502126c060446f88de1e2a3bac76f17ca00bc2f285e108322e8a237c77508de01de03b900e8f1711bc2f285db1802116a15dc57f18de0aec397452380a2403a266c501023504463b8876d022220a2230c57f06e61cbc0ba82bb91fa066644e87e281e303c4003407180e229cc5288147142d01c60388ab1027a2e520cac2cb055102ee3c987ec80e3050409d8ae0805f00bc3ba83d7005e176c1f1876b0ee201c453a80bb001606640c2876d17c6001c0ab9079172e2f6c37e871719d902ee0ca80ba848741ec0c240bb8ed61dc42f283e107c600bc06e89bd0332176c1eb807114ea06142378c07184202d461c80bb00a62c4400b89f501be001a0ccc76b0ee201c453a876d17c61dbc5f0868f0d22148a05dc76b0ee217941f083e3005e03744de80bb07ae176c0388a7508de06143b68be30ede2f8481f8b530d22301c61080b51872014c0038013047902ee414802f0ee21db43b58b1f0c8a26d47f24071805e1db43b5877117c61dbc5f085e507c60f841ee83d7079e01c407e80bb01ba40f44de89f5032a20a40308bed002e2c442378c210d222d4c81f81118c8a26d460d40bb8eda1dac3b88be306e615fc3b78be1002a0aec5e78199017627d42938460817706643b6876b0ee22f8c1b9857f037600bc3b78be10ec217942ed83e107ae20240748b5302ea1f7c3f1878d0f2220ac47e80bb0e5e073c30d82430221066603880fd005e1dc43b585e50bb6174c1f183cf027206c4571813d17b615a40cc89f510123ed46108cdd08ba112c41442bb80e203f43b6876b0ee22f8c1b9857f0ede2f843b085db0ba60f8c1e7868f0a3e133409c81b115c604f45ed856b0ad21bc4258872b11f61e3415d44cd8ed61dbc3b88be10eda2f8c34783730afe06ec01787610bca176c0ba87e30f2223f4397845d105211bc2298c2088c306ec194812916f605d218ec00b000d0c361ee83cf06190aee44284cc83331dac3b883cf0ba601c407e83e303622b8c2f0810101fe2f4c01684bd0da214320cbc3d707c208f43b8876d187d01c63b6877100e218f40cac02f199101c601785e50bb611943b587710eda2f8c038878b10521f742bf81bb005e0f841eb8c6f00ca090458f41158c3617942ed83e107ae0904088c461136a20a205dc69106460aea05bc1bb02ed01c63b5877103761dbc5f087c500e227d42938329024901c63b5877100e22d4c3b7876d016e202407486a318a902de017876b0ee217941f183e1016e26f409580dc816f1dac3b7877117c204545e98519112a1f9c3b68be30afe06ec0178761032a0ed418e802d022204ac57185a10b96067405d80b717d90656471876b0ee201c45a9876f17c204545e98519032e225441e87e70eda2f8c1b9857f037600bc3b083d7079e0f14404812b0dc21acc016811115c616841c785cb172e0a8c1ad8139032a066405d8bec832f1dc43b5827d04f22c4458f812b180904563b5877100e22d4c41e876d17c60dcc0dd802f0ede2f843b085e507c60f84089811515c600b418e8395078a04ac06e89bd04fa09e45888c05163d065644a87e70eda1dac3b88be30afe06ec017876f17c21d842f283e307c21acc016811115c616842e58199012202dc06c89bc80e31dac3b7877117c21f1403889f5032e1db43b5877117c61dbc5f08691005e065462a8775999211ba0cac76b0ee200bc2f283e307c204ac06e89bd00c233240ca429d8bc2108a0cbc76b0ede1dc45f083230eda2f8c34883730afe00bc1f083dd18222f1c09581cf17da089c1058b1080e30c8c0dd8527024900be3b6876b0ee22f8c3b78be100ae00bc4fa81bd0a4e0ca40388c2b001e001c3b6876b0ee22f8c3b78be1053a2d4c348807300ea2c7c322882908de065a038c7710ed600bc4fa8b4915c604045e980fd0eda2f8c3b78be1053a2d4c348800f00e217842e985f70a1a001c8238a7500e601d458f86451f6a065c414429d853a003c3b5876f0ee22f8401789f50652149c0de80570eda2f8c1638775000e013c46b81290f8a1f1c3c5878d0fba1ebc6378a7500e601b403a8b1f137a20a413c84970189235e3b8876b0bca0f8c1f083dd002a089c06d8b11002e26f214ec29d157e01c4441c5e50bc217e420c47ef837a235a3bac76d0ed61dc45f1857f0aee29d40778bce853b0f7414e807107ae0b641098bae853b07f4156876b0ee22d24571876f17c200bc4fa83290a4e06f43b68be30ec20f741e7868d05ae11bc2218c57053a03fc01683110d5a1b84471878b163a23da14ec76b0ede1dc45f083290a4e06f44b5876d17c61d840928c4d1886) (ReplayFast.packedGroup 6 0x7c44b38aed0bfa2b9a477c8ef19a9257663a8251195d23de239847519a123be2368cda85430734150485791da215c1fc480d83922032432c00b084520ae3068fc08ffb0ff432e877d10b11f8e8028f888f671dc43b587e28f072e7c7c4477d91b222f23bccf8f10950f8e38683d79f2e23ba186c1cd1f1507c63b8876f11ed03960f8803180061e0c401402f839a2eca016c5ed00061e0c4544027806230c40178c61079e0f5c3b5876d0e2a0d6c01685f9192617dc65d85f3195e1c4c29d876f1056326c3d980270c2a11ac02681f903ea1ff480480e510ca1ac446c895d1f2900be01685f7197617e464985f3195e1dac3b687130e2a1be42f085d302c215944158ca30a1202c427281f9005d00b63b5876d0e261c5437c83e107ba0f5c1e790330efa0d640b08c8b005a17c42fa8267162e32ec18780b105ca1004072402d8ed61db41f083cf07ba0f5c819877d19361c541ac86f90bca174c649830d0bde099c657848108d61bfc016430d8ed61db438a83e1079e0f741eb90330efa0d6437c830d0ef100be37c876f016207d401783e30c9a2d943588bbe87c71dc43b78bd10d622dba0eec3010241009e37c800707c6174c1f083dd079e02c405681b106020a9c0fd81dd004e089a186c5f10ed61db438987150df217842e983dd07ae0f3c187835b02c215943d98b170a120394090830d188a27cc1738c76934721741fe499f8016089a4b3c5ff0c022cca47bcb4715d6180c59848e3833e0482017c76f0ed600bc5ea85ff161d22961fe88a38006215c476877690133f8425d40e58ee21dbc0728b7716b617fc5ae430d93e60b941758c4c81cb1dc43b78af315ea17f457740819fb607ba018c76f0ed617942f080311862330c64d861701ca32bc04085f90bee20ac6498cbb08d61d040178bc90bfa10645d54081995e326c37c87710ede17942e983e1079e099c04085f5192612042358b170f66238c404402d98961dc41f083dd07ae0f3c645830d05c600b45b38b22810332bc37c87710eda17942ed8cbb0e8200bc33b8ca90c7a18fc003808108b91de665d83e1079e099c1ee83d7206632bc64d85e50bc2174c649848108d61bfc625851106260bac2768b6481cb1be41f083dd07ae0f3c2f985ef0be240cc7c68779048a228c58b88f7033e039416d9002914732ec1f083cf07ba0f5c45290328ef317cc2f88c931f1a1dc43b5867308ce17b43bc88a281cb1be400382a701ca046247bcc9319760f841e783dd07ae40cc3b8876f0bc2174c625851106260bac2768b6f15e217fc5b848a599860d74645830f05ca22940168c9319761db42f085d3189614442768b550dee2dca471c7fd0c9e2c1c5e28603174d235e5838b090bfa2bfa455c7410cbd22960cf86f9000e059406fc0df0231221627682e716c920263b8876f167a2cec2fe8b2e8ffb1dbc3b58b0317911bfe0cf80b08de722ac2f640318bb6174c1f083d7079e0d7c2b586ff1986326c63086f30aa201343fe8caf101217e42fa8267006232ea404ccaf19361db43b585e50ba6324c240846b110a2f0c37b8bc08ffb1dc43b683e107ba0f5c1e785f30bde17c48198f8d1976324c3fe8fcd19511ff63b7876d0bda228c45488ed1122215c3fe886703e207b421f900708862edc5ee40318e8200c237fc5db0ba615ac1eb83cf06be09146618c9b18c21bcc2a8804d11ae32bc404900910ca236445288e30dfe2e12471ccaf19361dac2f285d3090217d44b38cba8dff20243b586ff0dee2f0a46bc04d0ee21dac2f986731f1a119c7d59008910b1db43b58b8517121bd45c340318ed600c45a286fd165920f632689a5012e2a2a415c5e50ba617cc2fc84808f9717942e987cb090d20a660e844d19c5202632c8651005d20164cf89b3013626323f6c1cb17311f9e3f389910136268a3f3c09701322a223e5c5e50ba61f9a37cc5e50ba61be402787cb0fcf417c3e347cb8df2013c6188c9b0ee21dac2f285e10ba60f841e78caf090e09a423987cb1926106420487e3965e2eac3278ba68f970f8402783cf04d20f741eb85f90bea40cc3e58cba8df31dc43b685e50bb60f841ee83d7079e305c64d845d089618f44148ca904821f8c2f885f90bea32bc8198267197619dc59b87410df2330c029877c8fc71dc43b685e50bc2324c20c840917422c6c3138b9c8fbb2a144d847cb995e1dac2f285d3009e014464d848718621be43be847316821d0466147c78ee21dac1f083cf0ce617cc13247b183760c9409447af803209e402f882e81b30a3406c47938b5a1d7a3bac13301f1107e17e82ab0746046220ec41d0bbe107a3b0c4a50b0617a236ec4ad01b11a8613a867a8b171a842c587388b8f1db419b869d0dd511be1f282bd04790a761b9872c84ff05740034243802607920bbc1bf00c215f40bb419783760dbc02f8176822b135c26041118652149c2e587b1024900c6088800f1f3e00c2088c5db0bca117401881150eda1dac1f185db07c20f5c5de908304822c84088819700ca00341218a76822b1db43b5877107c617941f083d701ba26fc66481150c7a090208ac76b0eda2ef45908063022101fe40281ee80fb06fc19485272136030a018c76d0ed61dbc5f2802f0bfe2c4c01883e107ba01f4019c5f9043d00c63b6876b0ede2f940178ba30bca0a743b6876b0ede2f94017807f0062))) (q (q (ReplayFast.packedGroup 6 0x15aa61cc383048130c61d681b296c319dc5b08630985715942604c2191460fe260ec6d70c0d306e05880ab050f0a1c06e4c1789ca0ff20f8c1f11f0930461958310834b069413080b0980f423c82c4b5b85b62d6a602c44907de10fc600c4c50a7613025f6c2e503dd2f9617581ee97c7137c5f0c4c5097d2f762b284c2962308a45884bdb85ce0a825eac77f0faa052a5e9c1b101612f461be828307c92f3e38e869497131c6c38a858517112f2636b860a978f132c34c4bc585ca3e1234ac6d70d292f0e284811a97830ab40f24bbf85ca2ef60f781fd17692ede46d8800976b2d6c0f24bb3823214bc2844bb1825603e25a5c4e916952ebe27283fa975741343a64ba99fe610fa5d3c33304492e8e16482a697430a3c0f14b9d80223e7a5cdc53b0986137c5a34b9990a20fba047c8230efd022e047800501152e5e26084bf09ea2d9a5cac7190e2a0eac3b54b8987021cf25c3c3310dd52dee1f58b77996a074a5b9c2e706192dc610481ee96df13542604b678ab2157c2f44b6585d6219a5b0c8b711412d767e183ea934711b44d1417f82fe05925adc2ad1f092d5642e83fa96a71cfc35e4b518cee1822209c41320a106060b381c3030217a25a5c2eb021d2d2610081d286e30dc45a3c46b07f92d1623583f696830bac7c44b3d8fd60f1259bc8db115d239647288dc96670dc41fd4b3188923e0a597c52d0dd520d641a9058964304ac58fc00b00792c7615b8f8496371aec30181ee962f0cfc16d82aa962710241fd4b1183fa078a587c6d70d2d2c2647285ec960f11b421e8fa907f92c161fd8b039fea12da57cc10d15eb1c143bf4af38f0a2bbe4128f8495db014c7fe4ae7869e0aa21a8c35115cd0b3e167902e95d712a406d4ae786ae0f92571c53901f12afe16981e680d302d40344a99855a1a9a545c40b07f529d616588ea94e713942748dfe94a3082c0e949f785b6421a4fac4b71fae3e124f9c0b50ef61e8403449eb86020aaa4dfc301210d26f63de84eb0d7526e626584b6936b04ac07a49039136242a47cc8190f0d23b60bc808c91d70d6415448e590fe12da46cd025087d235e7f684b691a3014446b48cf889a10f2464c01120c522fe22483ea9173153425d48b588da0ff2449c67b118e224a457c6bd09761cfc29d871a88df0df423748ad837641ca3d7c4990f5d20f632c883c822306f408842bb83760aea44ec1bb203111860dd84609123419c82d47b18a421ec2350c7690d411dd60058774853b1d9414e48478ece2ed241cc333206d05d60dd81748e971d8c3a5474d8ec61d323a3c7630e8d1d263b187488dc31d9c37047298eca1ca20e9c1c903a507560e481d4818b06fc06240c1837e0302094c1bd025104960de8124824f06f4093472b8eca1caa397c7650e5d1c9e3b287268e5b1d94396467b8ed219ea409c84710251fae44e87ea800720e400148279072209a3ecc8390fb11f0641c87c08f4b20e43d2479d90721e723ebc8910fad1efe44887be8f4722443d1479b91221e6a30cc8c90c3121d6464887490db2324436481991922062407c8c9101d2226472888890632394418488f91f2223a435c8f910d520d647c8834911b240c44648a9917e23423eac8bf0fa9227e46c88b88f4323643d0489991da22ba3ccc8ed0f31225e47588ce912b23ac4564619916a18622f6c8a90bd9172e44f85ca912722642e54843912e172a420c8950b951e4e44985ca878b210c1e2478790820f12001c78700051dde3bb8002833706e40cd40c3837e030a3b6c1cd1f750a7e0e6829e83df072c0f741ed839607b20cec1b903391dae3b587928b171db42c540d9838e036236ec1c70db91e2e0df878a93670034582499f8a6241d24aec1c320f123ce0e090768ee3129482e476f866640e206ec1c701b9035e0e380d681b7071c06d4185838606120dac1c1036906c60e081b08d131dc434446878ee21a1a342c7710d091a0e3b886828e7b1db439e46ef8ede1bba3afc76b0ebd1bb63b786ec8dd71dbc37546e98ede1ba2373c76f0dcd06be0e081ae836707040d9475d8ed61d723adc76b0eb51cee3b6873a8e731db439c47378eda1cda405c8e5101523be38e8718908b0f142e590531089235e0bc816a907720ec1e248bd878a211c42248ab833e02aa044c04f018e0222441c19f2109219e0e58fd090cb185c3078f129053031c05446ff80a61bfa2e9c4e50ba5122e2f68f911179121624585d10909205602687cb88923ee23d9c61311551be648188148bcb3e643f845e1839601fa2edc1cd1fb1174e2a58ff887c71c34479886687c3184c3a083e287bb002483141f19f32207a0edc4ed07f9009e1f083dd0df207c401385f913d5009e0f8802701221be43b8876d0bca176c2e985e10be607d42448007110623bc3e5821303b6004431f8b6108ba1ecc5cd882919b51f2e0f886f9000e0f841ee899e8f8f2a6404b89a88bc30f840f886f915f10f3e5638095137107c60f888830bf2174c2f28027012217cc24488ef11ad07c61f083cf004e024413286f90bca17843e587c712ba07c443280068f97009c04887ca93631b5c35d48d78ee2235c4d886030bfe2e9a4d8c7710ede2f143008ba8934b0ff44b3c6bb10b6236e45f88da83af07240eb48f1917e23c247bc00701ce046a0f8c76f03e1235e3b8876f11ad23be47b88ee83e3) (ReplayFast.packedGroup 6 0x19dc559891b093e091424485b9122910f648b81cd1de610f42078f90a0cb05e40b24f91848a07346da8efb08ea433400085eb07f2215442c87970f521df4051865d1f2208ec33b8ef89f23433400890f51f22433400881e3030e07340fe80230246046470681890a46392221ec917039a36d47798efb08ea433400085eb081e0fe442a8859112a3fcc8328e0d212a07f45a886091df219d411d8641088610f284ad0cd002243d40e681fb03c60bdc18382370462322a832c1cd081e0fe442a8895219a004477d90f520ca3be433b8b5103fa07ec0f185f705b608c477f90c10d0a005c48d506590aa2254866801121ea073411d81e303fa182c5be8efd0dae24f62fb8efe9233073477d8ef9212a24f248bc1cd1b6a3bcc77d84751ab6245c8328d1b016a246424f84890b9e1082832d0cd21ea07347798db51ab6245c109800d006e048c77d8475080a0fe442c877d10aa225c0f28f8b21aa0cd483281fb0bee0b6c77f90c102563832860c4ed2181419615681cd216643d41229065004e0e841d785f71dfe1ecc78087150e621c7434a8efc922f43d486681cd122e346c00682130075245e05a840b122d201e19a81e48f2b0bb43ca8806a1f30ec42dd81b2a1ef131407c49418b0a1cea49ec67712b524be0068036925b0b340f0491388121b5c4ab490f816a243c48b801b1225249e2298c56922b250404a892e9223245449689271221245649e89150136246249ec095124e24f287ac1cd03963b1a879c40907d525ae2048958928b25144b589410cb2256a4b5c64f0c9a24f24afc5ad0e221d6a4a2c95f12d619444a250f188960faa493c099012e249a877cca90e5543b63cc884b07d943ae16690e6a1d312e48268b0ea1cf003410d81e4a1cb10541f550e38a521442870c40b1de5437e0e681cb21bb17cc76350db816a008286cc4ab0d11435e1c0909ca1ab003410990cea1a711ac77a479d8f3a0082868c01303c1433e0f1837d03c93f7686682391fba18fa21ec43d1de93f76866823907023f72231c5f91de5117e23185d908bd43360e481cd1d19432e29686ee8f3b1e7442950c988160faa62ac5b718a925364a6896b0d6225a2863c21703f5431636b909f0c15430e20483eca1830ff485fc7c1021942f62398440a04b409425d50bb8b06117285cc32d216d06d61d481170b6a06d285bc28b06ee0f92386c5510e1931066208bf5216b071c0e2800d21693fd60e081c51fe942d61098036a167072463581cd190e409e00981c3038a409a858cfeb097142be2738ff8a15b0d740b250ab8386071407a50a9838e07140058036a14f18fc32083810b1e1ce2852d0a309421a242408485052a16e405450a3894219a41448688a143102430483f9213f2174458509d8c8618fc2538688a13717ac3bb509589561a0a849c5b5035d424608783fd0f831f0442f508b874616bc0b081b0a113185c2a884408d673e3c7cc83fb0d6607ba63bc1cb05c631da841c6c7170d41e63648b86a0ef14b437650758a0612fa839c33b0ddd413e827822c86470c8c34886e0a0df16cc8375071815e02b42da81170752014c0d8506f87561b3c3ad50698412182c67381eea0cf060c82fc00f01e523ce2da88f297a314e437745898b06162426040db811a021c14680da804f009c5e84181804e06025cbc027172d2d9e0138b6686a3009c1a84761804e1d82237c02708dd20e60138838a0bb009c83445e9804e17a21f2c02707c9416e8038adea0a704f45274b2d80861e12595cb2b165a1bd4594505187de234e42888d2a09b21fc469504787da32d40ea4b118c122c44318503d83fa079281dc5a7073a41ba81cc39d0e99403e80783eea06f24043a6502f94ae2af409d8b82950315940b34a7d93f62a040a08a7ca033031c01c501391fa06640ba500f83922122040c1cb0101403610481ec80ff072c27682eb00fd40261718f849157014c45545078a0e0c3a803cb93027629c266ac04919a9400e3d380a09feb0c0408c4089801202227f6cfbf03a93f9e2a684b89fcb0134220448b89161eca7f0c40507d927ce26583ec8d6f27cc35b4fd99f823f464118f84992724e464948ed80a223b25bbcb7707d93f361568fc7801e05e407d4fc5831201240a8904b021d3eee0e58fdb1fa9202627488089f732a9c549810313a52ac637a8ab09f6f135c25f485788da215c5ec43f789be0fda1fac6af07e926f617389bc9f6b1ab43a54fab8082001a7d1c00d042600f27c5c00d1f151ade3a086b69f37119c3394f9783b208fa7c8c1f303c53e3610181ec9f17084c0f147e388ce1f8a6ffcfe7053d33b680981ec99cf1e244594ce585b60ab41534bc183fa2f02671c1c9195d31d663a867a99bb2c0c1fe4cdb8dae1ada66ac1890145334642e83f8999b23c43864cc984a207b2661c0490f0932ee26584b4995f21241f64ca9a11e2102651c54b097527ce46d8fc091870b8c1864069808601a2392c04313e51a8632485ec84eb09d435088c31196233448088bd11361c943a64c9b8fe23e3c0f74c938f7a31fe44c860a98ef00c40f7485790ae218a63ac8c7121131be632812882c7058c0034c618812315e1f58743a12e0fe236fc28109360dcc2bf81bb11fa232c396872f0cf61b7c3a183c498ab19c43af4c4d86621bb2625c18506fe03e2622c58d18870de40c24c3f8b02)) (q (ReplayFast.packedGroup 6 0x2e4c4f68b91171e1d941b983290a4e0a0424d91010f9a22f40c581248687071c0e081b706860d1c481813b15ba2b7c4c8910315b544160e381b7038607145248a7114de26144e38a6d06860d1c881c7650652149c140849b117a440647488cd0dc21c7c33d50ff94de04ec56e50fb827615fc56f49038382070c0e289db0276271a327c5dd07aa1bc439d81c70382070c2f383df00e2438482989ad0c9e240c14090fc9207070c52485dd07aa1bc439d8b930afe0dcc0e08aa90b4e0e743b181b70bce0f7c48188bd121a1d3c35690fb21fb1a2c5c750fb836e07144f681c7135a178c1ed849b108a149c3768b909207070455485a7073a07144f681c7135a1d8c2f183db036e0c6c194832116ae2e445a78b2b171e126c37690b90d5a1b245c5874f171a14544814b2b8bce0f7c345464f8bba0f54378873b0382070c03890e120a629245c983731552169c1ce81c7135a1d8c2f383df0c8e1a1c5c7864f0502126c59581c513da071c4d681c1155206dc1ef83cd04ce09a40488b3d16ae07cc57d8017064a030c87ac78f0f0d2cf607f831b167a0672870c1c103861c0c37b905aa0a707040e186f50db3414c55742a5869e1b641c082a487c7185402683490aa242243a083e2a1bf41f442f83f881b70ebc33680db04d543661a682a8a1a706f40dc84e702112f560dd81b917a943363e9814a96671024599451f8a3e1a3c37050c78b0e0612860c1170b6a06c285cc3370d3e1bba84ac049000541f60e580028c43188434c50158312041a06cc0d9094612bc339500b8e621c627f5c415041629443048fdd91321fc2331c66309421a227d1c4731f653e4643484409977131407d4c8b800a41f262bc4cb161d2ffe2e785d10846100a5d0c39f03ce42e40f24b6187d6109c1fc4b518c1a2282588c0091f3d2ace7ca877d1565275e19f8dfe92b308ac0e9450787b607041e681c50232141c08d4955867e0a7a4a9c60d16c1253e26582531975252e26f811a927707040e289d702062b0249ac2d901ed24ae0e081c506160462493c4e705c6176a492c1c7038202aa48dc4050071246664b804b185d245e48b891500ae20a483144cd838207142664917992e013462e4915982a22de0238c968fb705d40cd87e50fb520a60078c14903704946328b62902f0dcc395480b8bc61754403c5f70f2b17e4288408f811e0a823a2c41508122ffa36cc34f0e291aae20a86d707da083430546858022405233cc40b00fd19762a784ba8cb700dc01e84ad01b116de63c82eb189d144e23688a48a1f0cac0f2448988ea402a228c3290a4e049c35580c2889f144c2e7850e887b14ac2844389812a0e640ce4285865a0a140f98224864f0ca437041ad87120aac0d683a3036613f41934389875206d40d983278b5e130a18ac54f09710bb611c823307c90b3e118823707c9000687a85f90001095625b82539fd60fb2125c3810b15083642888b0800343d4866824b001a084c00085f31742436434484af007500060e690cd21ea092c10980011de6094c106826103f617cc2fb82db07560c1c1cf8efb1dfe2514706846709da076c4d2885b0dae236c77e86bd0e823c043988714841b094c866824b21ea3e2c119800d0426079486a81cd002a00040e481cb0bd60c9c64590c70be60c541678335066e3bec2fb8efd006e3e8c77f86d7014e10144b48c93129e247c4988679041a0e5407f879484a7433487a824b04260034000825504a60f2c1ec825b019a07ec01b85f702560c42129d0cd21ea092c109800d0002094c13081e303f609041d4804f1051095686690f521aa092a129d0cd21ea092c109800d000207346458f8b0482031c4038036849710740e690df1df6346c129824b1de6434c4a9424b839a092c77c846721be3bec77983f910aa225412a90f5039a43345a8867703fa18142fb8eff0dae3bf4136c2d703c9095686681cd0022249c6ad424b88ce073486f8efb1a3643d400080911de6322464290cd039617ac12586750942094c1fc885510b222543be865d0cb60e6c344860504da083c147825503c6206c2fb80111dfe356c36c874518ae1144227889a84a70734870424b839a346c779840f219a119c0e68ef307f221547ee879704a6004c1254253839a437c77d8d1b0002024487a81cb083a25544ab86790bfe24d4011825306520e24130893b0c9e09544ac881707560ec4418894b125603fc176424b839a3bcc23383f910aa225486690df1df643d400090b30daa1074305860503fa078c0f28233066e0f94130893b03f6193c1258958864f43340e6825303c60794119832b1915094e87a90cd039a083c1088c8a849716dc1d580db8bee1d7a06bc44b1ab5000687a85f3000102ce3cb802080f7139c25b4001839a36d477990f5219a3bec23a843d0002102403d80d91f16035a03dc4ad0946254a000c409219a43d400880b3039a36d477d847500020fe442a88590f2e225445b87a90142092c129807b04763e2c0f18d1b03fa008203dc1cd1df243340088efb191232140e481cb0bd619dc5a88b110c0a07f4221832703c608a4118807b00de18bc342892512aa0dcc2568b6301b6202c00a820c887b073487a90cd122e004421e8d1b0426078c0e68db51de63bec23a90f5087a346c86689170022084c01d840507f221643be85eb047608c477c86851232) (q (ReplayFast.packedGroup 6 0xf34336875f0d5a206c526852718a215c4527873d0d1a0c9c36580db0d9a23845238091146a1f94082819c98a30c8c88085270652071c0e1813d1302126c1408769064a166c0db83d50bba0f7c422889b0bfe239c50c86e10d1a1cf436c8a2306da3e5c518481b838604f488081c1038a1b0c3608a35023e03fc3d8cc510cee314a192c1c3064604f40e0839d07320e540388a2514e228d2191c3230bce0f7c19290fc8e93169c81c4325838a0c8c4f683251722149c1948749038629240e389ad03822aa40db83d507be0a0424d87b103260dac1b78171169e2c6441780171f2e2bea3d8c1c513da071c4d681c11552063c0c58399072a11445948b570a3f005400b828515f5064e0c9849b050221141e281730f1a32043c581890249064e140819282230a04293832906e604440c9c193031a206a088c3730afe126c1408527065221140c58110864b1d2419181c513da070c0e389ad03822aa405f85e31f72147c192831b06422bec5ab8b4f16561b0c5c780710936169c83981c513da070c52481c1155206dc346869f0d3a2e2c80385790a4243ba3a4c3230382070c2f383df0ed21d8c5c780710e471984343451f864644247dc8723038a27b40e18a49038e26b40e08aa9017e178c1ed81b7078a4164640908f0a3e2bec00b87b117161d24377451f864644247dc8723038e26b405f8b2b0a3e126c5c7510983822aa40e1839d072a01c43618b569f73070c1918a4903822aa41ea85dd06d60dcc5a78fb9200d147e0e289ed038629240e08aa90bc606dc1e290591902423c8398749171615e4290851f10892b76640852511d11d26346869b200e15fc3954723838e26b41408b2b171d0c8e05f81c7038206dc0e18903064604ec1b289910e4616fc2e485c30a42146c2938acf15a62b743b786c100e229bc88387491179441e2f181c1064a0c8453d8a910d3e41ca537c5e307b6070448688ff0e961ab4375868d0d3629ba360c5e307b61b04376476f8382070c1c5839115361b0c038472383820c8c09d81c71322240c05f81b703860f542ee876f0e460ed418d832906422a6c56e8a9116562b6c24d86c300e2315435686c915a6167c3a5890b113643ec7dcc69d0e7931562f183db0dd91b0e2f183db0d861bb2391c323027607040e18723071a0e2c1c88a89153629c40384b8d87be0f341334a718baa0f3433686cd0ebd1c8e191813b038e07044c887230e930a043a44a6f8e562b7a391c1b7064604ec3b7836516c631944818723025123be0bb8b5c91d30064094476f83821da43a4cb2b15b51c8e19181c10276240c0e3899100322adc390c0150bc6179c211454989ce12ea191c1c307aa17740e2832314e21cf42a4864f8d3a1a6c07b45498bba0f540e1832314e21cf40e08a0f071e240c2f383df14de1a2c53685490c9e0d8c1b08a2114661c842ff8a1c8e430f541ef8f968c9f070c0e389850502149c19487670d1a070450785d5036e0f3445e883b11d21be419386ad0ebe193c04a8097145a315452e464f8c8e070c12c866d1459189e00a84208a93070c1918a710bba0f541dcc71b0e750c8e0e081c3141e0e3c4818367077229bc194852711de0c8a28fc18d02490c8e3b281c3038e26140e08a0f017e17540db85e707be0f3467483230eb601c42d3868b14da0a0433b8baa86471ab405f8ce90eca070c0e389850bc607040db85e70bba0f7c3458a6d0cee0a042ff8627117a2874510890d11d21d24370851f064601c43468a6314661dbc26e82ab0d9e130a1dcc3670eca1c740e081c3141e0e3c0e38985120602fc2f183db036e179c1ef83b90e2e01c4674868b0dda1bbc53686ad0d1a19dc1408749120a243484788bd0e560c842bb8a3309e31a7c53143b98e3a17541e683b90e321d6a1dcc1c10386283c48181c50d861b0451d811f068703fc62440bf8baa07040e183cd038a1bc4327875b06861b0c360811f017e0ee448184f10276299451d8105189113c60e081c5023e2a6c569810318910ee60e081c50bba0f54378873b038e06dc0e185e707be2aa44d68b93149227b45c68b570eca15fc1b9851b0b420c6c1ca868b171e0a0424d8844817f1bc42ea83cd0eb61ab43ae85dd07aa1cec0e081b7038a150c2a785490772440436c8765017e04f48818fb9154e146c421888909e102fe3b281c1038a047c0e381b70386280c4c08a35148e03fc18d83950a3613c4628888b110e1c8c3e6883b0f2602fc09343b98382070c39043438c9e17741ea86f10e7607040e1834307721c860a381410dfa28521dcc6f10baa0f343ad86ad0eba071c0e18a4d07721c84881813d1302126c2488a4b0cca290a390d1010a4e0ca42ee83d50de21cec36c87650a92150c0e381b70386179c1ef889b11ce1a2c3708721108a441409e89810502292a882c1c7038226241408aaa877317741ea86f10e761b6488085d5079a1d74323875b0d5a44141dc4a4d8382070c556813d14991b660e081c30db144160e381c3220604f41cc8981144a126c3338a4aa207071c0e08989093612445558665154544060e081c3038a270c09e89d287730edc1da83b90a92150c0e081b70386179c1ef85271136239c465868b0dc21c7c33d8aab027a292a1a1c6f10baa0f34327875d0c8e1d6c35685dd07aa1cec0e381c1036e179c1ef81c50d1644141a18aa9135a) (ReplayFast.packedGroup 6 0x9e40b881c513da1a2c0db87af0b92170c29381970e2e066488483c48f5f071c4d680b71632017c13c81c513da178c2f387af17021f7c2e289ab105d1f7e0e389ad038a27b405b8b1900be09e4346817103822aa434585e3036e065c3f787df0332005c6328afb024a41cc0c587170ece0f1205bc68d02e2071c4d681c513da0704554868b017e178c1ed836b0e561d942bf811107820a045c786ef0c721c5c5c18527092e018405b88ad0fbe0634632812482230dac39581c7135a070455480bf0baa179c0888b8f0c722e0c24b80610fc21e3c0608091012a025c5948b850cd2121a3f0c1c7135a02fc1b5872b02222e3c31c8b8302e21f840bb41118eca071c4d681c513da0704554868b0bc60f6c0db81110dde1c5a1b5c171038e26b405f86370c762e3c5c180610afa0dac3f080b686d7071c4d6849b050202fc30d85d50bce1e3c43688c70f16115433d809108e6191c2438b8482e31a2c05f83bb077a0dbc0b8836b06e62c645a78b930c6e2e3c54781c7135a126c0e289ed0bc620bc2908527171642e438b4a8f96322d3c0e389ad038a27b41ed83df002a005c82b8afa94db1cbc24b8ca8949f070c0e3898514921a2c05f82790502288431b88d4948f17541e68a358eba17bc3ad49b78c6a414a435c49700c2210443584548e8f1a2c51a80bf20161a3430d81c1038607143a380710c9e07040e18a03073a166c2f183db0db2414c2b889b70e4d28d605f900b0d1a1a2c30d85e307b607040e18141028e1d1c03887030b320e444708a1506ce1ca44dbc8f5120223be3a586ad0dd923860e281c30c9d23560e081c314da04ec56d48938382070c50e813b14f5210e62a87b18bce0f7c3a8c5ef0d111d1e2ea83cd0d7e1d6a38bc68b0e2e2e42395c68b0382070c82d47239f9207ba38bc1c1038643fa370c68b0382070c5ab8a93027a28d236fc1c1038a046a366c71b0baa0f342fb85f30ebd1b2e44b88d48d1707040e1816918b91a1e0e381c1158626dc04a8b388cdb0f7c1e68fd28cd70a0433d458b8502126c44944658556130c180880a87731d0435e436d8552162c26040bf8382070c0b480bf18b90c96812843e86470c8c37e86f715c10c8e5588aa8817f178c1ed81c7038206dc0e183d50bba071405f8323064a051c0a089c112fa2cac508876909360db41dc864708ca01c438d83910e761d3450a8905120215c41b3908f0f261cac293868d0dde284a232c3b903860c8c1928147038205045958a110292119230ecc6f108511de847872c88cb070c0e381c112fa42cc2f183db0be217cc2f7866d0cd61bb44fe80af1412284c04c8c3b186a30a42fe85ff0d661dda1dcc1c103860c8c192814702822cac50881c5138217541e683b90ebe1b2c366811f141a280408187b08773070c1918325028e07040a08b2b142202fc38d875087671c643ae436d86460c940a381c3038205042ea83cd0b2a166450680710712070c19183250282051c0e08597141216643358070864b071c0e085e707be0c944c488e116560c8c880836d149a149c0db81c103860c94501857308ca11dc0388599113623f448580bf07aa17741dc86470e361d343a3873b07661b5c39586d8877307040e3832513120c8c88081c314060db4526852708ca15cc0db847700e21664555889b017e0f542ee83b90382070c03886d90e2e1c8c36f4477864644041b68a4d0a4e0ca423281c103860c94501813f0ae602fc85985d5036e0f542f385dd07be0f34477889b11ce23f423b86870ebe2aac35686e10d1a1cf436c829d0c3a00b223bc5e707be1a2c0e083250cd62a8c3238465064644041b68a4d0a4e070c5018573036e23bc2e587cd0f2621cc44d88cb065204fc0e389892166178c2f38aab220a19ec4748a45153e005421083f108ee18440164a458f9a04a2477c32303820c942ca8597154e2a8c40dc66b103522760e083ff0bfa2a7a40dc5d5079a0e26365875e86db11940e083250646070c477836d071216542cc8aa70d8201c2232c1c1064a179c1ef876910350db60e083250386280c19191010bc60f6c290851b154a2a9c36080711656441423286ed0dde42e4364869b151e2a4c36c836d06420e5c44e44658382071c4c481c31406179c2ee805700c2119455048ef8382071c4c485e707be238624d881b8d162aaa1c4c3230382070c1928a030ae606dc44d88410b9623f480b87cd064607040e18325140604fc2b99101017e178c1ed83890d1a1bba1c4c1c1038e26240e18a0321660f542ee8817155e1cf434e8a8f06420dac47488ee864b0e242ee83d507720c940e18323027a2cac5258389017e1c5c3a8cce90e4719dc6754325838e070c191813d13022cac525849b03820e240388763064a166c88080bf0bc60f6c0db83d50bba191c3a6890b0e361cec36c85711136149c52686ef0d1a2414847890b036e070c2b8872b11360db42908a310d3e29121c4c1c3064604f42f383df07121c8c525438983860c8c09e9101017e178c1ed81c1038a0e2440d8a4d0d861b0451a811f01fe31643a886ec903704f40e185e30bce17c42fe8419147d0e26191813d0386314c51281c71302166c88085d507aa17741e6875f10361ab4526852718a215c4527873d0d1a0c9c36586cd11c2291c51a87e5020a0e22629c3250646166c09e91010baa070c1ea85dd07be))))) (q (q (q (ReplayFast.packedGroup 6 0x9a206dc197038602dc0e08a0f038e261409d8095145a1a2c0c8809102ee29241c781c5138e17540db83df002e28740c687170ece0ca441d89010332036c038419983860f7c1e6874b0e9a1ac43238a3b03e609aa0cbc1c3016e0704507868b1492050c85981968277070c05b8a490d1607045078143216604ec0cbc6f1148e01c4380802c827707140e180b7138e071c4c2813b00321c8452a418d838a070c2f1864f20e504ee0bb813b038602dc52481c1141e0e3c0e38985017e178c1ed81b701861e340c681970e2e1bac0c985c7201628cc5f583610789065e0e181c7016e261409d81c1141e07144e385e30baa0f6c1e6845101fa03fc0808a3b14ca0c4418984650a1906360e181c7016e261409d80c30f5624043c68a490382283c1c781c5138e1a2c35681970e2e114407f8101031a28ec532874b0d9e01c20cbc177038602dc52481c1141e0e3c0db8193032e0f141b08a330d7e05ca0cbc1c30d1607043b186bf00e1064e0e281c3016e271c18d8321147628cc361817282ef04ec0e180b714921a2c0e08a0f02860e3c0e389850e5605dc2de857b031e064c0388197050a030c3d5819912023ed2142c1c50386271c0e38985216600645ae4199831e070c05b8a490e560d9c3b281c1141e0e3c0e289c7017e186c2f183db036e1eb43c6908f078a1ca4194868d0dd61c5a0cbc1c1038602dc50781c7130a0f7c1e68091012a28b413480b70386070450781c7130a025c52e8095145a1a2c0c98071031e04ec52480bf0c36191c334874918ea23520c9c1c3038202dc50781c7130a17541e6819314ba065c04a8a2d0ce22e34366875c832f02dc0e1819314ba1cac0bb857714c60704345857b205e16f452483670eca04ec507838f038a271c0e38985036e2cf451d86c30e2e0ca43c383c50f1e1fac061819d002a00640808a5514ca0ffc4cf4193838602dc39581770aee298c0e0868b0af640bc2de8a4906ce1d9409d8a0f071e07144e381c7130a06dc04b8b3d14761b0c38b83290f0e1e3c06180c10032015c3b88a5482ef1cac0bb818f8de217541e681c103861a2c39580b714921bdc51a807082ef070c05b8a4906ce1d9409d81c1141e0e3c0e289c70d1602fc30d85e307b606dc39688f511fa23fc48088bd06360ca41908a3b0e2e28cc36180710b4e1d2c44d86ad0a4213c4375413b838602dc52481c7130a1a2c1ef849b092223543318a5c822301c4332875c816f1a2c05f861b038202dc481813b02ee063c08883b5068e1dbc38b852703261cac87d829d11f63194094868b016e04ec0e081c71322240c0bb818f02220e34544838b032e2a6a0c9c68b016e240c09d8177031e04443b787170a4e07040e1839100e20e34544838b1536071c4c88365017e186c2ea81b70bce064c46a849b033229f431d8abd00c215f414288cb0f1a21bc44d80c108aa11c40488ac30ce2121a142c1c70382264424d83df079a19ac2ff864714f607cc13341998936017c11688110f1a03140cbc015002e0a1453d41938382071c4c881c30c6a18dc55e808b00c230520c7c1c703821a2c05b813b132202fc0e187690eca235456f86350c6e2af4045806117cd05de0e381c10d1602dc09d8991017e17540e183cd04f209cc1408a7d1512235431b81770cce0eca0bbc1c703821a2c05b813b13220a0446a80bf038609e453e8639157a18dc87d872b06ca186c191829d11fa06640bb411183821a2c05b813b06ca240c0db81c307aa177408885bf0b86146c290852715a62b3c38b86c1220e01c445e8a6f0de2438434d87388223070434580b70276240c05f861b0386044418d832906422a6c38b8a910d8601c40b9872b21f6438414e88f51202063c2cf8ad30d9231520c7c74b0d5a31520b9c3d50bba1a740b8c71b0e7104460e381c10d1602dc09d899106ca240c2f181b70bce0f146408add156e26ac09440b78d1602fc0e381c1036e070c1ef81c5155227b44d68171032e0aec38b87670a4e04448058a4700e20e740c98b8f016e198c5c240b7836e1a2c0e08aa9038e26b40e289ed05761c5c3b38527032e05c40e180bf0222402c5238071073a064c5c785a7016e186c248809702e609e458c86370e5615fc44d88fd0e5d05ce3c388450f1e05cc0604111838a27b415d87170a4e1d9c0cb8171038e26b40e08aa90d1606dc0888b8f0502126c0c9818f03160e641ca84511652147c370411183822aa434581c30bce0f7c088839d073201c4594836b8cce1a22088c2bb0e2e1d9c0cb80b702e2071c4d680bf0c3606dc0e185e707be1a241b588bd022223fc58c805f183e022c31a872b0afe1cba1b5c1c513da0aec38b85270ece02dc0b881c7135a0704554868b017e186c0db81c304f209cc58c8b2906d618e4333872b170601c42bf872f092e169c65442bb8bc60f6c377868b2212065c05b8171038e26b40e289ed03822aa405f861b036e070c8058a4700e21d8c4218b8f0502064c45e85c30a4223fc5c5872f0d362e4a0cbc0b702e2071c4d681c513da0704554868b017e186c0db81c307860c6c19483210dc21c5c5a786c300e2169c0cb869d0d3e1cac5c5857f0a421cbc15d88fd00be018444d8b19205e126c31c8b8e832f07144f683290e2e0c6c37085e3210502de0e289ed0bc61a3405b831b06521b848418716816f071c4d680b71632) (ReplayFast.packedGroup 6 0x149c3b3861b216606dc54f80c3092e21ac44d8551084a10ac4738aa3064e0fd42008cd6818702dc34580bd027e42cc5ae40bd8d1602dc88090b3038e07040e189811406051405e8019018615bc5ae40c3816e1a2c0e081c3140642cc0e38981220202f40a287850032005c05f807d2016291c038859b0172186c45885270ece42cc0db86090d42162a05ec1c103861a2c05f807d2016291c03880b71406166c0e389810d1a02e488083290a4e1d9c30d81b70186031452580bd077a09e450f86390c6e290453686d8817b070c0db9101038e26040e08a030b360314525839d017a125c0b889b714810316140849b0179030e34580bf00fa402c05b85430a7a0454670407d816e1a2c09d813d2202031405f868b016e04ec09e81c3038e26040618a4b09360a040a280b922020ca4293861b2166070403e80910312025404b8127144a290c3e4818d118e01c433d8649005901f60e381c31302126c140807c818b071c0e189810bc6179c0bb40c3838e070c05b868b027604f44c0859b0172440419485270ece02fc2ea81c1036e0f340c780c31432036c2e5889b0f6a1f3447e8129143e09e40628a410c6a044436c8a230de21bd4422807107321d743338a248253063c0e191010652149c30d83db07be18dc36c8847146207640948015044d03160e381c31302178c2f3827900c603140bbc0150032108c51f4111831e186c0e186390c6a288c39686d881b702dc345813b027a070c0e38981017244041948767017e070424b84911482290c31c8a1f01b609e4038839d02ee05c2061c0bf0d1602dc09e818f038e070c4c0859b0172440419485270ece17540e081b7079a030c24b84911482290c31a86d903161bc437a8110831704f40e181c7130206dc880859b031e030c24b8a410c6a1b6431c8a23002e09f430d81710e5a062c47d8c65024d063e0e185710ade1b6431a8a408187005c13e80bd817a172c3da80c282e3071c0e189810c3606dc2e28497148218e431a8a230db222f447f872c827702e434580b722020ca429380bf038e07040e18989140615cc09d8a79002e063c0b8849709362a84555863914fa0dbc02f87ee831f070409d8a79038e262405c80b70d1602fc2ea83cd031e125c24d910315422aac3ae86350e31063e88081c1038e262400b81c3140615cc19485270ece06dc52285cb0b2e2a8c2ff80db155504ee0e081c713121a2c05f81c30bce0f7c09d910504f209cc53e8a830c722a8424b836b02e104ee05b81c10386280c2b981c7131202e4345910106521d9c05f861b036e04ec038817702e2125c24d849115422aac55186390c6a428c53e86d915060dbc396839b180d05c634580b70382070c03881770b32280c2b980b92202149c3b380bf0c3606dc1ea85dd113623f414e81710db105de1ea85dd0de21ce482941738032126430e413b816e07040e18a030ae602e434591010652149c3b380bf027607040e389890bc606dc2f383df02e62aac34480db0c8e440c3338aa30f26172c54188730f9a291404c847911d200541f88421153d05ce30d85d507b606dc1ef83cd0936162c2e58647148a1d7c00a85f7044904ee0e0868b016e440405c80bf0c3617541e685c10b2e16545518aa701b62aac1c481c1038e262419485270bc6179c323889d0cd6232c4668add148a189c54f40db8bce0f7c3328688817302dc34585e307b6070405c813d02822ab437780b70d1602e409e81c102822ab42b980bf0c36070c2f383df0d1a402c52388e100e21b642cc905306e61cbc47a890101b60edc882874d0c8e1a2206dc68d01721a2c05b8141027a070455688e10db20dcc2b980bf0c361cbc47a89010386402c523807120a616642f183db01b60ed447740db8d1a02e434580b7028204f40e08aad11c21b641b98573017e186c39788ff0386402c52380710ec6036c0db88bd02760e5c370413b8ec607042f183db036e0f7c1e688bd07362a0c37681f30bde099a06dc0b70d1602e409e81c102822ab40e289d3038e262405f81c314f2005c06d900b148e238403890532152302a06dc68b016e02e40a081c1027a036c55640b9816e1a2c05c874701b70f6c2f186ee817307040e18a4d028e284a05bc68b0bc60f6c0e381c3016e29244c280db0502235405c87170f621bb205cc0bf016e036c34581c31492071c4c2828111aa02e413e8a1d04e628b41e081c1141e07144e383db079a149c09d812701fa03fc0808a3b14ca07cc3688312827702dc06d8a4f0e56070c0e3898504f2288405f868b14920a0446a863914ae15ec1de861b0f8a423c0c7872c817b06240c88bbb024d02e60e181c7130a09f450e8273145a09e451083db0bce0f7c00a80bd0172089c11286890476098c60640db8382070c05b8a0f038a271c0e3898514921a2c0bb813b0122062404a8097145a29740c680db07760d8451981730e2e149c09280bf038602dc0bb813b0122070450781c7130a0254516809714ba063452480db06c228cc0b987170d160d8c510863711aa01c40cb8191071e1f0c48081990bfe224a06dc1c103861a2c05b81770276024450781c7130a0254516809714ba06340388763032e06440c48a49071e07144e385e307b606dc06d82690e2e064c41d8b63120231943a581270d5a1484375869b14c509a62938329107d06361ef83cd0ce2)) (q (ReplayFast.packedGroup 6 0x183c1eb86208f1f010c001478d88a643ca3b7c4cb21851d7602287848e9b11c47e486d8813f1e9c04f47498dae13b417389a48e8f209414f4743a0460fe2397c8990c091cae27682e721211ca6276810e8e43048c083471f8c1a00b238bc84921e51c46100870399360752364c40b0d911c06024802c8deb1b5430546d984061b6210dc21b12591b860fe8bec8db30b8c0f746cf85ca1782366c4e71fee19aa1ddc4cb056e0eea364c7432191118610584608b17132c2c546c3882a082c5bd46318bda3e544508851113e3efc1f586310c02074a1fac3f50c6119c6528867107d5147e273851e8d83102c1fc43658a9a01341b246b78b9a176424046af88161242350cf070c1a3c2234fc4e707f91a767e181108d370eb40d8469790fa01ea345cba9109919ee1f690970cd519c631486088cd7139c1fd445988b217a2334c5ab187d199e0268d8e8afb15f443b46658c222122331c8d30d2d02360428aeb01190dc630a83708c9f0cd429781368c930f046dc46378416411a31ac1c3038e02120a7c16f029d18ae3cd87f68c4f01ec20582528c4736e43088dbc8c431c7c38543f5913e1fca1e2c305210d0eee1e283bb07e9187e7eb84b68c3b102c82345ff90be0fea2fec5df0a21176e1cf83e48b971b5c19145c98e1e0dec39c45c784161aaa2e2c6151b7d170e42983ec8b8316bc0d745bf838a070c07945bd83aa3f443fa4599890616ac2d884c28b1742c41f6457d9f7e3e9c44b81d507da180c34b457386060a9a2b8c301054d15be0e485538a361bca293c5271b7d150e6df86131b8914f62728b088a4f18546dc4439889210e2290c2030a19147e28d88811171146e02680028a27080c5e4450f85b60a9a286c2eb03de2edc4d844f189ee134425f449b801e03e224cc79710aa0fea24bc40909231d0c1f64129881204a2216c42d097111c615b900888cb21744288b6088c30754228c6930c1510ae3bc83ec87eb0fbc429884f0ff222a431081d6878b07247e086f3201e22a43fc86990c56075a1e1d07d0de50f0630b8dc4877b10ac21783648777188c30f81d7178e22a43fa43b78886063a1dac409195d0ece2a586171fc50e761018409208d0e6e22183ee871f0d242a785da8713413434b436d8692153c6ff436b81e640a407d436590fa12e21a3c6151f450ca60e68fd8864f18345594323839a26f218dc6130d6d0aee0e69080853b012c289428583923ef2140c1b9207509f63088b30830301440c040bf84f202fa139c1cd212909ae0e4882a84d3012c58340c185020302111c32d0a1d0886021909a83e7002480c41998eca11820cbc49b0cd5064e2bf88168323088c1ec8220831f003c476418d809a42220c5c57f053901f61d2807c82ef0ea486041738a6642e20b8c33d17a105062969078827f0e944af413d881204ee359860a8253132c093cbaf09ca2c0a088c41507d9030624d80c10f2219aa06dc12b16d623cc08c40c589da0fea061c305054d02f62c2873881730a0c13240b7802208ec0f1407d8e2216b43ae40718382070c34580bd00e202dc03e81470282030c05c85971412165440d8a0c81871bc452340b98d1602dc03e8141028e07040e180b9017a01c41c58a01071a29c44fe40bf80c608b205cc1c103861a2c05e8071017202dc03e8141038a051c4e08527038e25f43b380bf0c36178c2ea85e7079a031446680db14fa0d8c13c80c30b8a15c42b78a15140e18d4508867b0bfa191c502875f0bea1062061c8ff0c3607040db81c30b961cb40618a1481b7070c0e381c112fa06dc06d85cb092e126c50386391421036e0e081c30221031605c868b016e01f40a081c1038a070c0a389c10652071c4be8767017e06dc06d8a7d018a04462b8856f142a18ec50340c58d16070c0e080b700fa051c0db80b90ece05040e3897d038a270419480db14fa02f40388527017e186c2ea83db07be0f340628a15018618dc50882810b1617fc422864713f20d843af89ff03b217dc10f40db86c609e445e40c581721a2c05b807d028207040e281c3028e27041948527038e25f43b380bf0c3606dc1b3872d117a23f414082791136284453e84970c72281a05ec0b90d1602dc03e8141038207140e1814713820ca429381c712fa1d9c05f861b036e1c0c2cc8391017a28542b883670e5a23f447f889b117a125c24d8279140e284431c8a7c817b01f41c880b70b321c0c05c868b028207040e281c3028e270419481c712fa1d9c05f85e3036e179c05e856f140e18d431d8a1114fa0a041b188bd0bfa2434502874d0e961934357841914120ffc50640bd817e1a2c05b807d0282051c06183910b321c0c05c81c1038a070c4e0852702921d9c85981b7017a28143c98901111a1d343a586ad0d5e283406284b10aa6185401640c58382070c85985e30baa14241ff8a090ca600b2061c1c3038e07044be84970936281c31a8a10817b01f41c880b70b321c0c39f80b90d1605040e081c50386051c4e083290a4e071c4be87670bc617541ed81b707aa0f3400c84990f26172c48087cd0e96049c35686b10d5e03f45008a0d0a1a0c4438d836c80fb02e43b380b70d1602fc0e381c1036e070c8808527065201f480580bd027a15cc4c48a4700e216640b980b70382070c34580bf00fa402c05e813d148e01c42cc81c7131215cc34680b92202) (ReplayFast.packedGroup 6 0xbcc17e90b6972314bc63e4b8f840233b40ea4b8d82c206b2499c2fb060206c2498c5f70bf2113a494c92912621ac44994b8b85f607ea5c2c5830ad52e0e83a8503060a030c074811e96c70bc45b182a697030afc1534b75858e00025b1c2f3066a04622dcc0a90b7202b25a7c361169d2d5e25786888b27164c0c24b4f863e20ea5a5c30103f52cf6095811a96730a9c598cba105512cae7c2881f1f3203121dac1c907692ca62078c20818311ac0604b198b0214a42d485e895c72b8c3534b09808e112c21f4b07895618f2553c35d0746059a552c2db16d529ee2048b608ccb199445f4a4384a23bea046c1790119290626f840504a9228e20582010bc10a063b1828091271f0c789488d9146224a3e1c6111119086e009821a84eb1d9413a41498c2230120a2c12321ed023e04781cd08121f0c42d885f0e0a208c34b84e70d9a153433d84c5039a1ed40a2814902120a7c09182ad0936357a424c5f11da1210e30a83858be23a5a0a1c1e71482078a047c08f0bf2050a0a3c28b070a09020a1c843009a17d40a388430bea07340a1851b1196290a421c5f51d96050c78c44e386ee0d6a047c08f1e06212419f8349039a3c3478784e905ce210c45c8aa51e1621e43988aa6888b1cc4389408f8bee0734781804d0a9a21241a283411d92324464688e118ee023c1b28a7b063e081422284e281cb073407248498a9a01340e68a7b0ef621243bf4b0396e21de40884afb882a082c86d4af380c60082575cd1d001a3a3a570c0491b6d051e0a38ed4948717c479849b7840626da3fac2e31485050e27481cd0fea051c4128bdb0286052482488790975050e5a58143028d2b7e09b85d7030923860e688e095bb0b5c7484adb80823ff2569c7310c852b3e2728e9a9587048c08f41278812049a55ec789177d24d617281cd1f9e0ca43de8f8f12692a7e2728a9e956f132c5824ab387960d6a558c2d70d512abe2738aaf086a10dc8574aaf839a229421882ba955b17b4216802c95573aa430a8ea495533b7c30a8edc954f1c542758b52954b3c0c40a8f069547102433d4aa1898a1aa254fc61f096e21e44408f8f104e24d45e24a9b90660d2a329c6530d792a4e20482030bc12a461718bbc926b0ab414c89348c3f139430f88a6951f06e40de81068e131d8c3b28708951317cc7994a839bda18546f24a7d87ce0fcc21d4a7b809a153415d419d8fca067253cc5ef1da929c62f78f0c94df3c3c536c6171e05299678786131e11298e273854b08d63fe252ec46b0ba51436274850c8feb1fd43c247078e821c1a52bca0f0c2e39ea52ac6150c2e3d42527c4430c8529362a68fe494971cc48058715213a0f2c3b54a498c2a385a523c6151df5291630b8e1c94671a948738a3294871a1405b8a41855a07f45ba4a3f8c2a3c7a3fac4e90fe9259e196830e87630ec43af47f58f7e21fc3fa48458a9a18547f1414789d20b9c0e6877f05761c14411810f028e2f6a208c61312cd023e0e68c77011e3fa45ae82bb040a081c1a283410822138e271884492071cc4481900a94771cc43544a3585ca3f52519c5330dd928c61a483151fae229a50fc56900e11d1e50f8746945b3c943098f1e944b3abc30b8ebc944701340248ddc94433c4430b8f24943f07343c24a1994323cda50ecf1b0c263c5250cc6171e2d28464328f2c811f073404748498fa6208c4244a0f8c2a184c7374a059c9a199e02586668deb0ab437a86a693fb07f405b49f9910e13ca2e1c2730b85162e2a7858a84a7132c12987ae868f012c1a349ed90a204424dec9bd0c2e184c71449bd9c56185471a49b79936074a4d6cc4d0d4d26ae3af871287eb0fd40e947f58fea2d2a4cfc5f11e292646024818913021dfa423c0490312211c3bf48458992131c42249898652261636a8a9893031c1408749679f82236c1dc48438996210a486c4e90c3e2f6a3a7c04b1b5102ee3a7819d017624324afc551087d24d681e81ee925b17c478f48fd839a3f6c47e49038e2624061d2875e91ff012c6dd48fd85c60ca45e081ee91f71aa435188f5866e41da380c1cb0e0123ce202840291df0ab435448ed8daa1a92072c2e301c900c60e48203006123a60e285dd07aa070c1ed85e309ba24d2318c453045618c2473c8990c1123960e58fe891c30b8c57948d984a2028a46ac0d107c9023e171808e91a710545ae445988ae1162466c18307c9224e4498e6c9197185437948c7809a3bd2456c4c507dd228e0268f128f9318443e440318062332223ec47d08f617a244ec1c90e0110b6428887f085a0fba449c04d1ca11a2e34583ee911b18547934877839200b2439c6150bd921be2658f2e8917184c245486d900607ba435c4cb1df921360638086902b153440a484982a2041415048478faa0542421c4e905ce20fe47289b0905f1b5c2748322905713a4584481b85c63f5240bc7890db120461a48f0e8feb051425d47b18c221ec23f9c04d0a9a18447d747b188921ec23f7c04d08da42547c847e1874606c2219c4e7005a17b442e887f0d3e10cc25d47df9c2e17bc70d47678ed21d9c30347c98c1a3c523e2c4cb16111f0e204866a8f6b228c33547b1809a153446c87af89963f9a3d6c27308da21a45ec472983121ca23d5c967018916e62dc81b08f23132c03d4697808a000a310c1cd0d2d0f5e0e6854f0692))) (q (q (ReplayFast.packedGroup 6 0x5340718c4701a632740db82db060a0c2c17c83090002321409580ef03c20346068816305aa0f920f0c039006e42341ee804118b615d464a40ef836e04ac0de81bb037e304c0f082ad05aa3e141f28825165a30b4066897901de25ba0f0c1b7025607846348c71037a06e407c84db09b20dfc10f8203007a00dc4e584ad0dba06ac2f4437f825603cc60981bd037e06e41e98ba906fe0a4401c897102a642321bfc03d006e101406683ed185a1e3c429414187060f94145814083c30b5c5be81e501e60bb4167816b851630e20aac01502a9053600a814d02ab001422a414d9962034c64e84cb029a31c40718c47036e055417982fd06fe05ac0f082c7058631a41f28291007a10141568203208d0dfe0718c470256034c0de81bb037e00e44b789790a6206d62c684dc82d7038c6238155060a0bf41798cb1036e078407c80f302c616340b583e5030a035414888eb007a1ce42988b870bd2068c0da416b87a605aa0f0c0e30256311a0b5d05d055105560718c4701a604ac0aa82ad01f203cc2c6816b023614a426e416b81c6311c6588c850256055415680f3056e31a411181b7075205ac01b821903c105ae07981b702d6078683583e482d70a3414881e082c7419c46a415581c6311c16d8cb1190a034c64e812b029a31c47c28825103a21fc44b84b70972137c0aa8b0f196d055608d82db190a3e1440f8f8f037a06ec0df815501e603d44b780f1014a30b47ea85ef1955055629d82db190a3e1440e88971046072c0aa8163110605e46168c1300861dfa0b1c53b1962316c2a78cbd0e321c745e3415582aa0de4818414d81c6311c0698c9d05b60c0417b830b060e32dc658812b029a20fc0afc4e502bb17e4646414d836e131407c80f506fe0b641f282131f1605061468036826721e427589b081c7034c64e82db063a01040718c8d02662bd454741338396042e2fc8c7081c7434c82488790f2232c40718c6903921dda071c00b05ae0502070c5f5196d034e0de81b905b6034c64280e101c604cc623800b029a31a415b8cb109ae045407d84bf09be042c3dd87d3000e055e29d81bb037201040ac814b18b5053616d80e10266311c005814183ca07f41098c71151e1c1440081ee8267038c07080d3190a0004005812b01f203cc26a84d719620adc6348ffd026605041d4814d030a2c440368073036600dc10d821920c10536005906a828303cc07c81bd037e06e44b8811b00da05045d483870d1d04ce83d8153185a046c64a84df0a020a7464640e385b6034c642800b01c206f40df81b90266311c09580f313a225cc18e80a500da054c02a40e1855a034c64281bd037606e416d801501c2038c0a680ef138204cc6238455022e05740af8bdd1386271c65e824b0dfa27220a6c2db01a6321407080e3001630ac07a8cbd06fe002c07a8c2b02f205f40de81b9000e055c0a9895d13a6276c08a86fd0e72277a099c1bd03721ee2071c2ad037a06e409587b9188d038615680d3190a06ec0dc82db18b6038407484c10a76038c5dd814a81c71f4c4108f8481c3034c6428c5b055a06f40dd81b905b603844e08bbb02ee3e1441287d7029614ec26140e181de0dfc26090c701c205dc25f40e1837a06fc0dc80150f9d034e16d816318b6034c15f82c301c2038c09980ef218e1302099c1bd037606dc0df81b9138225bc1d481ad019a0f92071cbbb037a06ec0dc80e9025612fc2608c4709be14ec085904b029503861638c690392316c0de81bb03722c4461681ad01c22704074812b097e311c26f899081c306f40df81b9002a03843e740d382c6316c00582db05520cfc06984bf098203ec07c84df0a760de4863812b1622311c7e28c2c81a7058c0b582a9073e316c00581bb036e06fc0dc82db09ae32c406984c309be0504347837b01c631145d4892312fa04cc09583e5188e03344c88c2c81c706f40df81b9002a053407187cf92e201b422a414d801606ec0db81bf037203cc4be813311a9034e154833f18b62eec00581bd037606e429d814d0fa21f3c824879f13b230b442380d301e604ac80a8c4681a713440de81b7037e06e41bc80e306be25c40698b66908f316c5dd81b903760aa419f814d0f9e1e7c4ec8c2d0016311407989230256211c62349d9837606fc5888691982609fe033844b192905ae154800b02ee06b426184bf1622422c622812b01e5058e005816b055243644758163022a130c2608b6f1962050439c827f0d1f06ec0dc81b501c627fc50a8691142506d60de81b9208227420b5c1bd03720b0c16582a3196205a42b280bd197a05ac0da80ef01c212fc4ec89df02821a3c4ee41b5837a06ec0dc89c11406285407486f7097e41bc50b416b80162ee20b4c2a309861304077816902d6014c0da4bbb808a01246098b91962230b2269c4d3098121c636b841520d1204e1978b9082c7002c0b145758a9a2f5222ac31d17ed09ee10181c9081231848508bbb07f2124442a8f990aea3efc0ea836921be017413d842f0f7909ee24a827b08aa21c4409822c9777318431490a0976f014c07983831751176e19585da96371cc480587150b5a16042b442f589d63e3c7cc84e505ca2c6c5d7414585ea2e02011c79b10a2008c0a283ec8cb7002c095865a8f733e143dc8106975303cc07c858d03091b3e27286ce97270a9c15481e503ce) (ReplayFast.packedGroup 6 0x1adc83d856a8bd7130c26085290b6214422c7c58f0dae25a44ab86011271134e00082c709a5170e6e18d29121e35a22bac6d70ae9163e6b38dc1121e349a2bac91f123a005c49c44f788ea1242269c497041e434224bc01316ea000415382a9006a417401480f288bf11542b981730592432c25f428984aa00d414485f708ab1bb483b8533097d0a26144825486ff1cdc4a084d30e750a260e480010bf217dc2f98e8f1d363a5c14485711bfa13b41bf846b1d210dfe00082a705b607244d286d71d321a9c152c4c5092d0a2622f800105120bec22a42898392117c2fc8e8f0bee3a6c1448dfd09da0ab42f98e97006a0004859847906fe3a6436b896d0e823a7427b81f904ba0a941f244f783f6250c16d865913490dfe00085f70be611e41bf81c908be17e47478e9b051237f427682ad1d2e00d485982c507ca09740fd82db034613dc2ba8e9d0e820ee44b688dd0c062d522bac1c91d2e3a3c5ca871b0abe1cc42888e951d22177c33b846b0d0612044ad44f7897e25944b1893f098a1964301849088f31d7c3b585b309850dfe0e4845f0bee3a6c000837f1271117e0e482891bfa17cc74b85f71d3617e474780350052000485981fd03ee0aac1ba845f1a1e08541f29045074a0e8c74e89290e82248407f895088bf13b400081c9081e0fec42a88950c160dfe36b82cb1d310a2615681c90be63a5c2fb8e9b006a00a400090b30602107c08c811d055616d41d884df09ee0dd41f2825d169620e4149894d128a19dc74a86410b1212742f4425d839217cc74b85f71d3617e4747824505060a2412d847908ea365a01ac00105e22e02014c00100520bc419a82a6805300042ab80290ae200d41bf85030a02117a01ac0010aae00a418082ab06fe140c2ba84c1027e14042b8837504ba42cc0e48213042a00d47478e9b07ca411474e85f31d2e1d044b545758002155c01480e90ae10dfe000855700520dfc2b845578a5e14d425f402984ba048c00081c9026e084c01482151bfa155c26f8575054e03a426085a9100d15d600090b303920b6c17d8303021a0f9474d87bf0586237415489b120ba3a6426b80fa8aaf000425f85f901d2135c2b982a7170e170a12ec1230002097418083030aea155c29a80e709ae2e1c2c785f903ca170e0e48e8f1d3637f474c84ed0dae258a2c7c00106062e1c18082db0392137c2fc858f03ca3a3c74d89131d31163e0e4840504863a3c6fe90bf07f5155e000825d06060c042ab457580020974181830101d2155e26084bf0b5214bc3ca425d800242cc0e482a705560ab41ba845507ca07ec122802704ba0a2412d85f90bee117c7c58e8f1b2e3a5c74d847508f2137c27684c31bfa2e340904479839217ac3fe83fd0cee215442c8e95112e1df431f87b30e3a3a7434a87311d31117e00081c901d212fc83b82c705963a3c6878e9b1d32103c36b841d12ad115615583a117150dfe07484be84ab00040e48e93058e072474981e1800242cc0098b3883a30a4406e41af875204740d741a3854630420afc49d08ba117c2c7863e82af05547ad85511cc105562a6854b1cd50536420888f0aad052e1f984788283054c0d9411780162ea2077c4a908b9038e146823c81b3056400340d38a9a052a068c21903c501b60718c470256053406984c5037a06ec0df81b905b6002c07c82ad059632147c288250f4603444b8800700da010434840d185b6053406984c5001603e41658c85055a3e14412885105ae31a416a832b01ea06dc1d4814107ca16f40fe803d006e1014068829507d6304c22184530c823292069c0e3188e04ac0778cb701c6311c08b830118e2078460980d918d207240698c9d02aa0b6c0af815709ca32341018163185a067c2f88c5b192a21146554163965a21b20afc11b09be055e00384b7008221f208bc1e101a632740aa814d01c6311c0db812b08aa03e4079858d09b2058c17b8307022e2ea41f28215007a00dc20284ad04aa17a426f81a30235045e0db80e3188e05540b182f705b632140698c9d01de32dc06c8c69025611540798307028205342ba882505420cfc0f08c13070e05ec62d8349197a074408b815f037a278c25b822b000e21ec65287d302ae402a0e8c1bd0372046c4e684df0456235c5278ca482c70b6c0698c9d01de321406c8c6902aa038c623812b08aa15d44128f85100607840e48c7102c60dfc0e8830f07a20cb45d4803d080a1b7412a819f1295074663481bd03720b6c1e383a9047a27340e881ee8aeb038c62380d3193a03bc65b812b02aa214443f83ed096e10142728039007a3234148832d006511560718c4705b632140698c9d01de32dc09582ad06563e14412887f096e137c272811b191a0ea42fc830e81b3053416b81b7029a055417c822301de26cc0f3830f074e0ea41d5800718e20784077815501c6311c0de81b902562edc0b189cf185a03641288caa85f30b2459841e181c6311c0f08c8505fa0bcc0a680d3193a04ac0db80d1037a06fc0dc897107ba2c4462d81b3192a16bc2a6897a83c305540a680e3188e06f40dd81b7037e078417b83070256034401b896f042a23320f0c0e3188e04ac0aa80ef052e058c0a68b11185a01b41d4830f05a20cb4079803d02f210142e18c5a80db06f40dd81b9138201b418e4163837a06fc0dc8971006e0ea44b340ef82aa)) (q (ReplayFast.packedGroup 6 0x30ba2dbc1c103860f541e68a812159121e1af856b00e10ee6813803283bf17d40ef43438baa177402887ce83bf179c32383df03be1a241a141df8baa179c3238091090e0f7c1e682670382071426681190a0e0b6c0ef811b09be0aa421186870b6e0d641dc8fd518f231ec2a58c828773200446d8cb9077232fa2dbcc97193e153462e44238baa17742b483590acd077e01981c7038a077c0ec803708450d0e1e685d50c8e1d7c3e285e70122121c1ef826707b607040e283130b6e2794543834316451f161ed83d507be0f343e244238baa179c3238091090e0f7c1e6826707b60f5464b8bf9206611cc12884228b6f0f6c1e68313038e0704239883d19be16dc59347c584a240ca211c1c7038a27944d0801715d10c0e0c4823f838224ec54b40c18bc6179c2fc842080670c0c1ef83d5047a015c11f82290bc60f6c0e381c30bce07143e58087009e030401c803700661062060c66d0c36178c2ea83db038e179c1ef822708461f143a2848304aa309c5f88c37186a3fac105899501822bfa3e2c66d0baa179c2f88487185e1f1412a4687838e07043f386868fa311ac2398c348f9f15a40c047cb87be0f54007823c8f8b10545fc47bd88da0fe23ddc35b143d058e24b87f6800300040b147b980022cb23dac00116511ece00087ca8ccb0004332453d800214f21b8c00106e11e8e00087c48f2b0004556469780021a5a208c00108211d76000875c878700041e143b380020eca2a9c0010aa51e4600088d28f1f000440a4785800220aa3c0c00111951dfe00087808efb0004404477b8002264238fc0010e3d1dde00088728ee700043f74631800218c2219c00108651c5e00087168ed700047d0473b8002330a39cc00121291cde00087b48d3b000434e436580020d9228dc0010a35147e000851e8e4b000459943bd80020ef2016c00100590a76000829c868f00041a346fd80023f8a37dc00116a10c9e00083268de700047d9448b8002122a18dc00106351bae0008fac8dbb00044a943e180020f8234cc0011f0509f6000827c8d23000457c468f80021dda341c0010ee519ee000877a8bdb00043bf45c380021bca2cdc0011f81163e00088a08aeb00047ca4557800217b229ac0010f79000e00080028a4b000445244d388ea0ff225bc2db1525125e000878488bf102c15e444f80021c92190c4cb10190c0e2f385dd00ee117212ac1c70382095215ec00116b90ae60ec85be84c70f6c1ea83df079a40cc64388e1189109760008fe884ab2a1412a899d0136262a12ac1c703821f720f0c5d5038e07042f380a90156098c24041818bc617540e083d50bce0f34038818106b507362f185d50382070c1ea83cd038a17e47fa835b150224ac5e141cb8002214c4278851104e22a42f6829f0df61a620e4c33b026f0a2c1124029857a0a9a000c00103c204dc00081c903963a0c12e802905e20a9a014c1cb03923a0c01480358bf23a3a014c13704ba00d40e48e9b18da31a40e58e830daa000401484b1039a0fc427282550d1a0a9c2b882db1bfa113c35d89a5128e237442e87bf10fe19ac087810d097612dc292848f0b360c842b6889b105a0ae212ac0350052072474c8b2f0dd614cc12a425d806a072474d81cb1d0600a4000833705963a6459786eb0a6617e474784e504ab132c4b040358392072c01a85f71d0500d601a8000826f04dc12a4035858e42cc1548145054e0e7c01a425583960724741800103c30b1c0f04137826e0004163801303ca090e0fb82a6826f04dc00080290962072412a85731d3617e412182a70ae23a3c2278a731d3207dc6fe89370d4e180c262867a84ab00040e482cb1d32090e0e485f70dae3a6a09bc001005242cc0e481cb026e252415f82c705863a0c12182550bf217dc7478e9b06060f9427281c903963a0c2fc8e8f000209745a581fd042a343c1bfc40f0c16427c1fd430385560f2c1d0841f169604ac113425580020b1c0e481cb1d0600a42588dfd1262072c0e48e830052258c27485f71d35090e0008949058e07240e58e83005212c418083031bfa3a6c274893112c504de1568001054e000415681370ae607241218e9b00520b6c1808dfd09d21aec46e887f096e131426586a71d31090e15681e0826f0ab40e481cb03c23a0a014c1cb005207247418001026e0af40f04137839600a40e48e8300020b1c0e5802903923a0c00981370002072c01481c91d0642cc5c94137839607240148e830002407c0148243062604dc12181cb039200a4741800104aa42cc163902b002603cc07c8379098a0dfc261815b17520b3c0f3437f839600a412a84df09fe0dde76482898812426209bc02903960724741800104aa155c09b82c72056002c01481cb048607247418377051240ca1bbc1cb039200a4741837703cd0b26225868a851308640f24243839607240148e830002407c0e5802903923a0c000839f2055068e29a811e806b004c12190b703cd00a612a80290512125c10784d3051a24bc24b820f0002134c1418b4b051e0a341e590b3006a0b3c17683d308be00a42f985f703f611e42fc81a30552079420e800505921a941bf88eb0e1e130c2f5817720e225144888dbe85930b242f5908b0152163c2e142c9928a02b42c78f308347000423c82c903be068c5c48683128a3cc469285751e5d1a0e2f585ab090a) (q (ReplayFast.packedGroup 6 0x40cc5fc8201016a265a00ccc2f038a070408d83b907be0f347fa82650bba179c02b845d002e175400c848307fe002c1814423a04e0ee2210c0050b7d025642d88db136100660e381c1038600644028095162a017c5134095812a026455d408b877217542ee808b0ad2159c21188eb006642ac2f185dd0596137211fcfdf0b35022e64b84cd002e0ee47fa89170a7607042f383df079a071464784210b320994617808b129608fa045c1c70386110c00c808b182910861e683db07aa0ee47fa83df2066133464781c1038a046c08c84df097a0b6c0db8005215506de0e381c1015206dc055441b9f3214d21dcc103190d0d0e0e381c30c6a021e03b808684ab040425d41038206133412a8c8e8607071c0e2803884ab040c12a81c1038a046436f84bd05b6245c0e180f7055a0aee24b8aee8573005c0454255852e0f541e6807106b6040c26682970baa0f6c0e381c10386179c1e681c502ce014c00284830236046426f8503061e0ae401c866d0be61d1439282550a4d0ae62f185e7083108fe23688b51f5210ea0fac20114b10786265861c83bf08040f64103852e040c2fc85068207178c2ea81c1038a1b7c08c86d10a11040600188808183178c2ee84dd0386071407a801311d102e624b8824814307f420285e0812f000c2ff4033800a17540e081c30bba01c40b285688033071c0e080190066025c03289870136266204bc1c70382070c4bf809b12f900ce0e081c300c6025c03089fa8033006403080b88033071c0e1899b00ca260a00bc0190bee028400b847f15da00ca00bc033204e00640508033216a073c2ea81c703820f542f383df079a07140ef8053009e17e41ad82410be612043af80c10e2a02bc31d81f903ea046440587450202310460780170896313a080c1c1038a04044f389d5020a27c2080c10316b2040454a4103820603fc55a41df803202842fc81e0802f071c0e28afd13de005c4d741cd80a6059a050c3b9123200cc00c90b50baa07041ea85e7079a0714050823f039a13342db84830232046c1ad84df00e2077c29d85f303f20ae461a834719a50ae62f385e308361d1439282550b89077e66784870d1d073600c81df0382070c3dd81cd02c908fe00c85f90cda00cc00c90b5191e178c2f384210baa14441e683db062208fc6128bf1186630ec17384ed081e2d6211fc23f08da0c0c601423f8baa179c24185e30a220c0c1e683db06222ff45fa8885181102860508019006642d46178bf906060ae2050c1c1038a08fc0508118847f08fc62440a18066028440f8c87000a0b6c8368bb4814318e400c87a7014217e466740a18c720914643823f123200cc00c90b5045207040e28c8f185e31245fc84cd02360d0c64f84df182a02d422780a1084a0aea31cc23f189207040e2811b09be091448c8033003242d42438863185e325c23688b510b21ea40508bf9016a305411d80510302329c62e853b0c223f92243d0b51f32121c5458bf0890f42d445a83fb081e300a181c5e30baa179c1f8840f0906108412a423f8066006485a85e30baa0f6c2f383cd01fa0c4411f8cc717fa30cc66585f9090614446628421081e11b42768ba4847f00cc00c90b5047e0ae62fc8c8e847f03f42f185d5038e07042f383f10906144415c823f08da337c17384ed0f8d08fe2f180fd0baa0fc428881c7038a08fc18188851812319c0288c23016a25dc07f89a68573178c07e85d507e2144400281c7038a2fc461d82e709da27a44d4801705722bc200cc487003231ca243c3b907b607041e681c50232046c368830e8033312400c80050b7e0ee46438019055a010447044778dae41a2200c9b1079f236c2cd426986b2159403841df88fe16dc20040198032121c0e381c1015219bc05541b7848a1f8a05cc1c1038628a404a8a0880370fe4001885e8033077c2ea85e709060f3405c848700660f6c0e381c103860f541ef81c5192e40cc6478c2f08da1a1c00c898f12ee06dc008823b010e329c221861110ae09a45ec840509be04044318c491f1e047c16d81ef03fa006c01f8bf8836f323c23681c70382091c12683d507be090460a81b7089620120dbc61b0386071c4c18be90bc617541ed81c1036e0f3431d8639137619cc1b9857f0bde1d6c3768cb90de20f3c39686db180d0066343846d0c8e17540e081c307aa0f7c1e681c51122025450480190482305430d8061157618ec31c8ac90ce611dc5624019838e070c0e280188d0f11b40e381c3038a27944d086870033004411d8087194e110c3088857080a006401c8bf88d0f071c4d081c31452191c2ea83d507be0f341208c150c36018459a863b0c722cfc3398b3b08ef0dcc2bf85ef032e1d6c46286f108ed121e0ef80330baa0f6c0e381c307aa179c1ef83cd038a12041338925090e08ec64b8cad2066323c6178c150c2a1f441288a29134202d40308bf910ae003448d448787be00cc1ea82410022001a23fc5d507aa17741e6848683bf077c2f88cac880317541ea85dd079a0d742b3807084c7071c0e0847f0155077e0ef83b904c61eec34383df079a191c13381c7038210023ddc5d507aa17741e687ba84c7077c1ef83cd0c8e099c0e381c104c610060548c2e84c713341e686470772077c1ef826700660f6c0e381c1038a00140208c2f015e100401c822503ca0ab4131468780a6) (ReplayFast.packedGroup 6 0x743cc879710961a3c42a8087191a102c36083eb08523252043c0e1110a32c4042808684cb06f40df826d03fa00743cc8264910b02145fb84cb110a221c634488fa1da007a443c4cb010a2fdc7fe80410d3922160de81bf040200743cc884b0221021e5fb81bd037e22141368c69040200743cc879b0fe2200c0ea81ef055a0b6c1728086910b2fdc0f481bd037e07f400e87990d1e01047fe8190893302145fb83db837a06fc2058499003d030e16580c284cb2b6c3474085837606e464a808504ca316c2a683da90fb1a3c824810890f70b2c1534087854e3212042c00b0082012c0268047185a316c60980c702f2021c042487380820c72132c1bb037e148c609844b04c91a4e26583b283e313944d283fd19ba1a4c0f8438387062572436c2c70552141c1534573858e15ca432c2c70ae1218e2d4856a8cdb1024336486185ce2caa42cc5f31a491eae36b84ed05ce1eaa42bc409175d12a625486408f633c1c7818f051c961ec4785402985e200a2427c04b0c2a42f2423c043016a027e04f868e84bf061c26f812082ff013c0cf825f07be0d440bf425f809e097c06480a8908b184c2ab483f86f2056c2c9483d87be0bb486b81e68b330dd42cc44ef8f26221c27748398b5612741f2482d858e0792415c25b03f520a636b8c7f0a692086239861508962f6240ec2a31729205630b85510dd5169e2d381ec84db004c136480b85ca2dc2089c153022603d2315c62b0041074605481d1016120261d68118900f002c0958805807a00dc25684188ffb080c17287028fdf10543f14637882a18dc75247e79fba182a3f1c2e508ed198e33183ee8fbb137c3edcbe107d90b661e983d905b11f4630884490e2d1f3e2358cd10eed1f2e10181d48f93102420a8d308f8f156c5b747c5912e163a3ddc4d718551e867d38fb102911ad662580f48c9f193c07a452f8a5e03d22d3c099004109a613481ad17050bbe2cf86b481770c640f582ee8137169c04d865901751d861aa871b07560aaa00bc01717451d6e19d83de831706ec2bf8ca903151d2e645907a8d6b1ad43a5414b8b3a052a37bc5a1020a1f6a326c7690722193437b85a317551d167478f0704563572377cf070cee3c2236fc6ef032208941458b7c8db7152c37546d18c2a08ac226867707e9128e20d8bae83a3128c0e8469f999a166a345c4bd0d511a1e2048d2c8cdf16d4284466d88360fe2334c5351f320f0c21483f88367075c65a83ec835f06bc0d9463b88963c4a31cc565210e05a4475430b8616140c83a811d0242130c0738bb8822f16ac5ff406f800a04ac32d806f006d01ce002812b01e601cc1c181168c6b067c08d42699706140c1348161098518760b3837906b917fe2d785b5098517a63098fba842f085410b83de8bcf12fc33484c28bc7004c28345dd87a20ccc5d445db8a961bca2eac8651422184478d45bf88120fa21fbc2090d550be61fb84be802f005c17c45b7802e2c622ccc0170bb5116600b845888fb005c23e42cf802e0b3a176c01705d9141e00b8ba0899b005c85b4027802e009a243c017172d120e00b8b6686a3005c1a8446f802e1d82212c01708dd108e00b883887cb005c2f443df802e0f921a1c04b00050c9630b854b06490ae65a9871a84d30c1415541c780a6069c60d41c587de070e7d3858e838318542a686ea81ff185437940c188da2f62038c7c91125019620d869e80c3102415e40178bba179c00b845d001e0d0c0e281c301ea1314020844304b9017e30685568067135c16586a88033139c29240178572109462e88b700e20f7c00b84231855005e00c801700c201c402f88b7092e209407f83df03860714032825d098a03dc07a82ad059600cc7c38c8680e3005c21288b707be07040e181c50896114c6318cd915a6019454082690aca0014663807101e60cfc156874680cb178c0e081c30bba071426e80c101ea001483f406180ca018202fc1c3038a27140e381c513c2017c4ba447f84522b4a032c1c70382070c0328a0700be2632032c1c70382070c032806312f9109615c875d0fee070c0e2842501ee0ab423f90ab18d6002c0ea820b17f111fe0e181c5002603d2212c2b9098a1a5c42983ef0896325a1efc3df0573071c0e182b918290f7e23f805707be325c2258915084a14ec64b844b197e185c02b89150dd510962608423898a09721efcc97122a32fc2ea81c1038617742b38c9f02ce152c00283de884313a412a4061838e07040e18a7f13f601844c343ff801603d21efc1c3038a32fc60a8c970c2e112c21f88611f4e22b407a43dba19a19ea1eac44b098a1a2a09ec20302790f362628cdc87731fe42e1426584ca019a181c44b04b909963d0867a803300646244263808e184446741cd8f2e1a0a0dbc4df012d060610e81ec820711cc045c61514990066081808b003206dc0c08c18836f022c03881c1038a06dc0028265023106de00c8017036e18d460a41b790520066045807107aa0f3400c81cd06b63fd40db41cd8382070c0e641b787be0f3418182670382071400c811905b6046c26f808b00e2040c1ed83d5190e40cc151842104c606dc64743038382071400c8119011601c40e380a9000a0ee4132c2a30b7d08767c7868e8033015c21185e70bba11741dc8ff5003230bc64b844b07be0f6c10e8c6b07b6071c1ea83df079a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170a2b4c54b047d14e61048cc88937126c07d4537856e142a299c6a50d5214cc626413b881e082444c813a817f18a405f452f802621b228ac04708961e42168c2d10ee90fee20485bf17c60fea285c20b03a9044e0028112895f0d9c32641c1809a0702254cb1b00ed11be26c8ae28873013440a43bf86761b7a1b9c6170db5071e2e881c683170dcc0c543b18c261c1a069c04d01a50e96026895e8733184421c42df801e0b7a1cbc2d70bc50e562d58b8486fb16142e4434d8b760ec219bc0851939027e04f8c8c85df1d844d542d58a1616da11fc23f09750a0e1158f2684eb12bc25442679c6239dc0478f70846b14a429741b98816025a0cdc29516ad06661e98266832717940e940998b3a02620c5c1930afe404a0adc57b0ed21894654872c82971f6c70b413f953620ea082c4830985026628b83f3091e27e43c94077827e01dc51d837d0e621a8c19b828f07be14e40828759088a17bc37688f50bae173c04c4105827e01dc51d837d0e621a8c19b828f07be14e434485d90ba2177c37687550d8a026422240f5869a36ba05dc5b31201026e22285b31205020e40e8b95073e0c3a03bc73100ee28ec351833d066e1bb431e813f0ea6003c04180f4813312fc2b4407794761cc409f863d01320df416b80770479026639886a301321afc38a40998136026409f828b050608d439886a30dc61ab431e861b0d1a1bc435f85f50d8e1b1422283a50b0615740ad88390272117424680bb179a2eb45eb864f0a3a0a0205dc1b90332286c5298a5b147229845338a2b14d60c6428e85a5072a194413a409b813204fc11a87310d461b8c31e861b0de21afc2fa86c5088a0e942c1855d02c2056c41c845d15aa2b045068ad9156a2b5c566848d0ed2168c28e818a81331cc4351863d09be160c35f813f0e621a8c6158139051a0a2c14186e30d5a18f430d868d0de2111429b855d0ac6056c1f2883908de123436380bb0a2a026c082819b05aa0e5c17789051212423c43a83bf15722a345648993013219640a541058a2a06e42d081050b5a2d7c57b860116f1026e28a809b05aa06e42d085ad16d22c941cc8b7e85ab0b54500409b8136066c1cb82ef0b3e14544828907211e222427983bf15720fcc56443bf8aee1c9a0cdcae50332285a04dc515037216841ca85ad0336026c3f285790dee0efc3c940bb8ebe16843b28105072a066c3f487eb1062242c1778b0b01762d0a3b2ca3703322db23afca0b03322b422d6c7650aee16b22c1c13f046a1cc435184bf0b061afc22247538bae177c22e4751851e1a221d2c3a5094a2c1a2c1c5830ad2174422e45ad9082423c39345398e620a3c1a883df0e2a1d643aa86890bbe1bb229bc7310e2a11142c185af02c215a21d2c53708310d366c68dab011e35e204dca5f14ee28545178a3d072e026a16aca97152a2a742ce848f0eca062a09fca3b05960b541a68ad30e6218fc25386a3074a160c1f285390a5a1b8c25f813f0e2a16b42b4464f8af215dc53445ad8b06056c07a800f08b904fe398863f027e198452543a594760b54398863f0d460cdc222900b074a0f7c33f86bf0ebd0d3656987310c7e129c35185cf069a1d4c222434d8b9e2b4c398863f094e1a8c51d83370ac616b438a86ed15661d420b9c4750c26106c1fe407d860a140c15384c3097e05cc03e417b8602014c0cf8b6302f60aac1a983df1056096c14880a882f705ec1a681648937193c25f42c5801641ea160c2c1058a0f7a132c2cb05523edc26b811501ee126c1328587188519de22686dc8c5b183437d86770c59224e205846b0035224616b8fca818f013c06385b8911f214c3fc884b1f1e221e0f7878b99ca0752335c04705d3112c34c42df82f2415213cc209081e139c33585e110aa0ba416f87971f7e22540108a5103aa182413c878b06d243d2442c7310c7d1a6e095875687df02ac34d80ac82df1e7c7d3806b07de05bc65d487d81f200140b64757800a00e23a9c7530eae1bb41ec868887330e6404d4809883603123b1c76317550cf629c833d0dd91f6e1288d7a8f8b3a4c2658e988f6f1d8c1c89037169d142e2e885df0a151c3e879909716251b4e02386ea8d17080c38145db8a6605cc62682a680fb0aac36985ef00f912b600285ab0b5e02c2193c251064d072616b8b7d04da072435343db85862b9a13fc17920bd099625e815b01ed06f63e28b0e837708ec22b8ad282171c3c3454109893e12b4055410788121f74589406d810a32740368bf7021206f40df84bf098a1054447406d821201b45b5809f191a311c0858c95013e32342fa8cb705d617c465581bd0372185408387050b3504260848bf710e6027c6468085193a140413f8c468213027c6468085193a140462384df037a06fc0dc81090f6e1e5c20a801e813f021464e809f17ee0f6c0de81bf0816007c3cc884b0fb5027e43985db0376027c61641bb84ca2fdc0dd8b111825176e1328bf7192a06ec609846d172109fe26f85da84cb06f40df840b04c900260048006837706ec0df86830f3e09fa2edc1bd037221f21edc4df07b512660958118813f06fc0dc809e84cb073400f415d8a5612fa069c1bb0372034a070c6170bb5009e0fd8809004d021e30b846d0bb502160428c7102ba0214638849909ca17dc65b4085810a2fdc0de81bf110a32c41328c690402) (ReplayFast.packedGroup 6 0x229630a898c827b080c72f8e5b027a10243f8884b0a6a0fac0e9842704f520462fb85f51c7d0a967268e39054a22944088e3d0be6254c39748119c920fc44af85ef1cae247448887fd102201da452c9951149246e2f985f11c7d245623388f319c5229672b8e4b0bf238f4488898f12290a9672682a50bde17dc4c983f11c72257c71e42f9914a219a152c9931c72393415282f88e5f10242ab8929076a217426287bd097e137c5458b4512ca17cc68389431b190be62048e571caa1b5c2328e3d0be6254c7298557076a11ac42e84c505f1119620482030dbe182c23288b0854b38e44c98e4d123638f42f98e5308d625e4152872e923710241f88203111e246a4cac5f51c95264e72585f91c7a26467268e390be2254c38142a5854a01da1fdc44b07f5218e1008bec8e6b39dc2548e7286f700cc08a81950e6a0dec4a04735806604547db873510c5263e26b8076916f139445b498d88d6155c379885d1735262e20d86c0930f011c6a6498589ca09520dec2b7098a06f20aac1550ef9260e4d1855692ff0adc194497d856e29624bdc00310be1a0c7d3840916c200b2397c4491ca1138e27283708737112c369437580e6190a1adc4a90e620d6c27183750c7e0e6c352867510961b54397497988d631824bbcb4d0de50af620488770036109c15e48b788362d1a215c04b085513f625f84fd116d25d6025887692e30adc4b84809881620224b2cd4f12ca342a4b9c1410aad25c617382ba92df11ac336496d9c921b646f843b9877214da4b5c6150c2239ca4b4c2510fd9259e16d808092cb2c446c8471185b61c42032c46b00c9258e6c989631a19021e025808692c72c446a84961962235322d9c0030b652576101895c92bf080c7258e5312bb102423583f904f6064a4adc4d720e9255e20487ce92a71854729488f80ee223c4a8c4c507d9253626286fc8cdf001c24c8b6b007a14ac337403d865a12645b585b50079252e10480809293170c3fc82010f1624222b4c6170ad11416282832d063915a62728568928f1024334c6690e2d251629a85c31f1e1fe436c87cb1bf20adc2808fb71cf9250e58889291a9524fe22580c0927710242324689898a1a2249cc6170c2239d249bc40b0cc924c620a850b04160ab4011413d913204f472d492f8c2e3962495c2ad0d1524a622586d31802403a492c44b008e0182491c4cb12431e541de825d086e3fba48fc6111ca1187e25880770952131419f861e923b39443e88e4a9237394472584490406223c87949119222395248cc2e50651245e26f8b6a922b392472882e50c22244e101808092233924487c2e5056e080c2de490b85ca0202484c20101011c461568710920f131403b464fa08a193a482c5c30b1e338c3fc8895098a1bd40ea490189ca2a2a474c2ad1751235e27382e313e923568628bae8dc30b9415d8497055a200c37081e4865b1a6c1968b2091a714145208b6a865b0a44196821e8a0b0c740058b6b0932141401e420d93e608345e448cf82560c4a466c4530389086e5b58b3d07520c3c1668073043516be2d78b3c9197102c1f6437f86fe261435448c597923f740ea48b791f6130403b88748bcb2a2c2f28210915b106c54548a585b621ea450c21d1fa91de608887792019226e23e8402911313fc7db48758b0a15aa436c2a705520e7c189832d065e2c7a420c5010b2317e45b58b3d075243ac187442b88e609f20c2c1ef081210aa03ac59100ea061241cc6171063152c369466b88d619aa30ec61d02d9177e2d885df08f6144240dcb5b01f1205680281ee90230adc26b8e54888f111c277411b835e046a3ffc2ad02dd1fae2078b9f20191fa67498dfd1f263a3a2c9c2ad00e50e1e1c3859283330e840cc835e8fcb0d2414f47e19b720944765415d8a6205723c9c7931de51f0625284188f27204472547698bf23b320a7c14f01f51d962f88f0487df0fbc06e828707962f4a3b0c55916dd05362b6814c8ebf0f9424184fd09851d6e308802c8b6721a42d947599b761ce4727475785560dd4153449583860faa108c20103a9083e107821107bd068e29481a282b712540ad472d85161d6a393c00d03c51c8e27288b484cf099c7a647078bfe1f82381c2030dbd1bde20484a28713132c1c489b88ddb16c405546e389961e1204ac2eb09da025458943ff82560ffa36fc58f0b863efc3c488868db733940f746c7893a1172362c6170b851afe0a088028d53142c2f28a8a86ff082c1bf40d58eae2c7c06a821e8667013430b8876826704cc4dc41418096125a052c04b08da006a01ec12b0d3600f414880a5043e0f24199814101e5031606282eb0f821ca2351c4df1f6d1a260058bb08cb3080c17587028c9f0b042d1464d8c2e357a314c4df11c5085610a882a8c4b0b0c86c4169855605a415445d388da174a300c1230231178e128881b0ffe33522e7c4f1100d172623687b48b77061c24c45b7896610ea0b1c16316910236007808c87d31844224855710a20fa22d9c853029116b61568bcf103913be2ce83f30a2e13ba058c05301610e6e3548643098a0e6a2d2c05120c90f3e36b83cf0d71168e57382a705e20f7a179c3db07be0afc17982a68b4316847a385511e7916862a6854f1e850d0e1a187808af70b942bd4583903e3e122bfc54d068d15ee3918b1c8af30b9438845778c22)) (q (ReplayFast.packedGroup 6 0x7a459e831d0932173c26f803d05b602820dbc405036d087e2e785dd043e0f4c16c8ba88e571cac4f389670f4f17c477d47739faa408442741af9f261404095873d0abe06ba39ec50116791cae02489911de5197e2f78dc28bc7062439545858c2a1a622a2c4750bc5145e2f78f1889271c542c2873c81a717c478140a381a636ec2a28493131a034c7888a230d5a1bc477b85ef014a0a7428b868f0f4e41f4460846d147e3c7c3b987ad04a2028a249c54501a6288c3478f8f05033bdc4ec8f228147028c32f84930a820a022a2c0d3144626420ffc2030fee200c44340d3931a07fc6dc804d01a615144be83c30c2a18442f78de692fb01341b283c3098a185403b88678bde1ce66e7897d1bd515160ff84e19b720676026899081a701342f687d501a6125c40187f720fa22042a68985187a080c4c888671f1a29640e98dd305ba0b8413782b30532147c45c883b02a213840ce41ff931a012439c886913ce266c2a281fe93c717bc79f4545809200c42f78f1483ff1bc419b8f1903fe3bd212fc2db04bd07fe39d88dd104a200c02484e5130a15140ff499b88da02942a68a4d08760f9c1de498d931a36ec4c68f0512ce24b24c6c98d133636e43118552933726344cd8db713c615346da89e51b8215f63d784cb056e15f24f2c0770be2131429386fc93c704e43338990929b253403b499b9b7226364cd898d13ca01243ad8049000621a408185f11e4d264e5f6901c931b3c0c024800310d2040c78489931de617bc4c6499b93c6279c02485f10bea266a4f3c049132127964b3899e93c73c0c02485ed1fbe0d9426280770f5e3c2a4f0cb890551277e2f88d6493bb087440549db9b7200b42e2c5f10b8927661018bec90c73cec7b188631a69275630a802c92fb080c4be49698c2a25a24e9c8210c2a3fcc7ce49ab93561a0a4e8c78f1b99273e0478e2e939b21ec16587310bea14ca3dbc5f51bc507fe1728a3517da229c5e286bd03fe1eda4e5c61510ed1d462e88750902b02d42078209016702cc341412f825e18d408c84df05b620520f8c2e503e11c464758711210d1e0e101818519ca0e723a1c0b310a916ee23a82510f061d0c16d85ba93930e1474749c78bde3a6a3e2c4c500ee1f124e2c9671c2d053e26284b3029d0bfe17f83550555047e0c3811e93870b9415d499d933a359a4e0c31d19dd26ee34787990402102c0b18af308bd186630c8786864f11d419349af9516425c46545a784021b0420585a68ef713b43bd49ab8ffe1daa4d4c2e5040600024d3c4df134b131414449a38bde3c7a197c00b065d268638f8dbc923f0cfc48f499d80ee358a4cdc20312ce125c7988efb1333200c5f648cf808a01246a1432f87b60b2c0ca887b17520d5419788ce932f0adc0fa443d863a347201fc43d007d2656306863093272b844c8c2030db7125c52c88030db5263624b8803040625e65f68f0c92d7023c7074967809200c24afc201043a3322477c20318ed20464968f048ef70bac3bd44658406103c3548ce50bc1055e2f88e5282ab05544ab8e4c82ab25b472686150c8e15ec09e88ef10221ab42328e6b02ae17ec0aa83e11bea0cfc4f5879288cb1194477c96d1c9a15ec71c899511de395a4a2c3b31cb123be30a858f1f7e15d47ff8e590a960ec438e83b3098a132c3e588ef1ca9247e10189670555246e4a28e790be63912408c8111cd217e4722490b92a617c472548d39ce217c4730457b92be15ec49c47359c8217cc738461f9236390c2fc8e648af704f472682f912be38e439a8e490406393c4698953123e17bc72b857b0c3e3952469c53505ea242c72b473592be393409e82f91c72080c4b287351cca17bc73482e50af6399c5f68081100218444118e631222229a39ace4d12be04f471c85f10bea39e417282031ce215ec73b81e90b7a0ab4489861112d61cd403b8731067e1314299890d160637dc4698d0a92cb39742f88e5a92bf39344b2895f1c9625b42718e3d0bee395a4b6c13d1c9d259671c895f1c9a0be43c087890eee2174725894310ce2d1c68482db09be2dac4b6495f8bf238f471c85f51c9a0be43c08789040639245f68e5692230cfc25442f985f2244449c49458bee17bc72149399c7a17cc729491185f224442fb8e3c9223393409e89111c96393c2718e56879b13941e6807692230be4232472f8c2a019217cc991027a393471c872f05f2242e2f78e5285f3080c0f485fb05f2395c7258e4f1216395420488d49217247c2edc73100ee176c7d242f9840614d47cc8f8f113213ac17c8e571c96393c72a84e503da307466d83fd048a19d439f8f9a85f314d47c782f88e5f38e44c88e4d0c8e257a359c03d000d13f67ef8b36827b0a94726813d0bde295c2fa85f709fa38fc4b78e4289fb0a94726813d0bde295c2fa89471c9504f672682a51c7204f423284fd0c2e295c2f98e4689fb1cbc72544658bf238f209ece39054a393423284fd027a3a047348617128d04f6101813d05ca244c30b8e6b081206145f185e089fb0a9471c84651c9a17c452b86b309fa2442359c9451cbd13f671c82a51c9a17c452b85351f1e080c5f284651f6e14044858df288cb264471c8203054a3934381861712723a04735840908ca01fc35986d71bf6212c73f895109f91f9e29b820b081e1f9a4a1c40f0f9d247621a842f18c1) (ReplayFast.packedGroup 6 0x11c4dd412f8e22080400781ed048a04bc70684e70c4e1e0c2f2412f82f21e7c029819f0dfe02a40b384670196157409783e4885f10d421786c8909b421c78683051c1d20d677f85ef1df511663cf84589043002c02981791099206e005819f0256206c24c418b898a132c0c5475b8896011c12e875b098a132c77c80771df91e7e0298563034e059a3c1c4c51f991dee5888d5a8ecf014c21b417fa10e23ac19582fd02fd1ce65888d608d7f01146af41b790ba21440db8a8a83db102c1008b8f03da0ab4011880281771c4c05d87188d23000c434844b1612300412e46879e123574339c615125118ce03b8f268c33013483e885310d2217c2a683c314fa2d822dbcf2f16223fc42258d648b6713140c54595a02233c22b6cd05162235122aad0111abd14862258ff089c31ecc77c44b58f663ca2115c22b08a626aa1decfef20fa0ef4379888110a612d41f983ec889b17bc70b4437863a347a168c437086a3fea126c497133102862fa8f1880d701ac12680a10af60b442268dbb09672f744d38c2a889b248426284cb1b821f4420342d189c202842bd82d10a4636dc6a18dbb008e15941018c771f2635ea168c0a10af60b44028800919ee248420a84c5099619942038dc085a313840f48db71a86011c22582030f2231dc67b8d7b0d6610141f588510eee0b42203c0771b7909366dc806b814215ec291806a848f3f1c26289208327326441a406b80d6064a052c46d0096248400180a5053a21a41f385b68327357c0c98d5d009600c44ef406b8086138405086f1048e01ac05084e1048e1ee440180430006214c14b857b0de2112c1f5825d098a30ac1268407050217d478244078086112c12e84c5000621a441087b91006132c203818a8877348c03b8d26880f080c4c9418b9e1601dc783406b8d061e7c00188bb0c22113411586330ed601ac15b818a849b0cdc28e800310d211b414e840708761654259856d0aaa32845ef42478f72200c3fb80430de2326464a820300623e343e589590aae093412382b3055e186227fc4730a761bca270c4e11b6a13fc27085210be2064c77945a78996083435584050a0a346a290ca430d7e3e3227fcef509c30284255c57b210e0b6c49588ea891b106c391448781a63c52223c54d009a03fe23580fe85a317c46df40e78ece20ea06ac04d13a9022e235808a814707fc42e80e68143028406a80a305a2013413dc40b0006025c42981b789be04ee5f088ca8143028406a813b014636e40db804d114a111c4c7886704f5111e02685b3092e200c6e686d9088d06de09d84e0822313b429040a18142028c06a813b0272121c026876109e21d7c2e881e9092e229440181b7022217bc67f41b782561acc0db811a890f028c09d80d5027233f418e84ab0082149c01640a1814604e40d680d5027602840ce8cfc8223340c4ec8cf881cf1e0c5f18b1281ab04ec05180d51b6e039c6dc84e1009a080424b81f50b66200c0888be5090e09ec2f7848c890f263c7db84ff1bd104466be8447056e263c6c340e7840204e42fa8f930a02157c25f8fb70be2046c26280e7000e01040888487091b275439c44879bc60fdc6f041118a0212fc09c8f930abe046c07482a705b607bc40188510221111e02685b31b050b4609d8db881ab04ec05181e901aa33f467d804d0322080c1688cf5132231dc67c42d18ec22fbc5f984b101fa13c42fa8f930a021d7c681853b097e3edc2f8848d098a34043738cff0dae18540e28c93161a111c37940d58276028c09c85a70ce60c740d7804101aa17d413dc2d111de09ea168cd7d1b12243c6c340d5827604e405181af063a01040f48687131e04547db84d705a214ec26f84ff090e105c06a81230e5609ec17186908e571ecc6c146879b0223bc6e446738ec2002c09c8dc71bae01341018c771afe04ac278875f0ba2046c2818ddb05ca16f415682b701f2135c6ec45a78276169c18e85f10082149c43b410b822a3edc0ca82cb0215169e09d819d1bad09ee6e98d7d040608745f241118a0212fc2628110827709ec02480030d1e217c3cc8f8f027619cc2d381930d1e3e3c0188d3b04062fb42f78d3c8ce704ec024827b01461a1c4af86730e5617c43478f8f04022fb424b87f70a6e00b430885f51ef6263c7bc472b80921a3c7c7820117da257c14b84970fee1cac29b802d0c2217bc431898f1eb91cae7b086d90a6e38944ad8f5e8ce71a3c7c7820117da257c33985f10ef63daa339c6730bde3d52343c0490d1e3e3c343820317da17d4694468780921a3c7c7820312ce2fb469985ef1a6d04ee024868f1f1e1e64001885f04f61cac09d87bd0b4e0fc44c8868685b33bfc5f28e0c82770124347896705b226444f1813b1e811dee2fa877a85b32644697427b85b2064c13d46b380161aca443c68f1f1e276213dc0a304f601243478f8f02722764443897d00921a3c7c788c092fb17c4024868f1f1e1b644e248c18db2383a443c761035e04ac278875f0ba2046c2818f0c8ef700c47aa467393b23d5a16cc049014604e416c80311e2a12ac2f7877a89571d8400581e909e20c74050803d0ebe43e424f84ab0ba230c4339477b9c221dec78c42d980920b6478144719c2211c478b47ad946a3c6216cc031133d09ee39582d90327080c236840904f6064c3de42d993ce3bd2050c00b07e2))) (q (q (ReplayFast.packedGroup 6 0x103c13c8e1b05ca11dc2f086a31c310216065806d00fa01ac048856d008e021213cc0cb03e6257422642598c2a0b220f9c1f3007a01f4035809100da09647c98565033a15ea12cc03d00fa01ac80882591e1a0b944db868b0e8a0adc4c78f0a84b317bc34341f38196080c03e8e0f0bea386c17280810be229220c7c0cd015100f6035820300fa0a5c01e818f03e63c8c14082e5100624ec04041f392ba268a0cec04d0109063e78290110be2358451f817f808e00b20a2cf2100ee3c72065c20300fa01ac07e8c770db2200441180cb028a05fc364857a82ff159408a8470828b0414065c07d0db2200c3df82e30d160ab44db8229040631dc020874d007a01ac02680470af6032c5ee84df021e061c54081790f76359a065cf211ac23f1c16f818f02f2136426d80cb08b2116a03ec14502fe01f410184091dea01fc4ae8834828b05fc051814482ff0674035832103e605fc0ce8ef5008e1a4412ac5f1148d07ce0ce8ef282ff067401e8ef6828b01ac01e8f11202205146b0407d83e6383403e817f03e601ac190806b03fe011477a8247889601820ffc57b01db15940768c2a827711940ff84df10a204ea0f9c07d014605fe01e8ef7007a384c03e810512ba01ac01e8f1f048e35840bf81f2848f07fc42881c1889643ca082c03d1e2101f6082807d0382091c3d3810503823bcc123c63903e5070603e803d102101f603e857b038218e42b28ef31f26383203ec1c1020a0134035807d0406185412382552022351a12ac76109e240443af8d6d08f614042fa84031f6e35c420288291add091e7068615048e3bca03ec1c1020a01ac03e82030c2a042c3b090110ce635146b385f50a0213c46b4847d11e620a2123c5011f2612fc11fc53b07a901f63238e0f00fa07a42fd41c1820a00f47828ef7007a384c035803d0bea3c8c101861503d240446b086d11e3a27347908829129210142828d20820b00f403581051e223bd478c807d1c2104167888f031c22140425f84c51f26156426b84f11e2e041423e85c70806105c68f418b898a275a073c0771e2d02161018a59092e0abc15987f7100622c43bb81d31f1a07bc13782e104b21be4073405d8256002c4038b210bae14ac29886350d6900f6101808500ba00f43e88255081224842bd84c5099626747e382ad03aa1fc43fb8fbf1f3221445b0858e807b080c042805d007a062c171808f12421d342de80810af613141568611048e26720c5c08500ba01ac0c590111a8a070467784150cca248426284cb1339070601e820300d607a418e850500a610142bd85f50f1e35a46b182e5041a16f46b3899d055a1cc43b883748317017403580d3a0223572042c32f00bb00f402e8085008e23ba042c05d008e0af402e8085008e112c3c88d1d10ee18542f88d24810b0174023844b010a1e7c2f8818b11c9021602e8203089601ac0f4808501a6385c005850520f610142bd8b7b0a9a0a0c0c0cfef120e16da069c44b00d60704162857a810b112c7848615132a062c807405d807a080c02e8c7700b2010400a843680bb00f402c805d040600f40358e1108121b3c78c8085008a15ec0cf8b3d0932137c25b4085805a060486f85ef0cae3c5202ec03d010a01661018d1f082a034c02c86c303a6016c315405980ba01643ce83ea81a71e444cb81630886114c31d847f1e2d021606980571c223c544ca8f131e060054101803d052e12c403581e90a0a10dc095800b080a014c2fa8f1905ca08342de8f17055a0d6c1e38ba8807b08fc0ce803d00d602440428c8905b2139c3ad82550e1e09e46ad857b0886208468d42d99de60b64190d0111ab50b6610180fd008e125c40185f505b108fe77a819d833a01ac4c886c9095504be272823e807b00f41de82550af60c843ad806b1ab62c440978d1a84ab153412a43bd9dea0c86190819d833a12aa12ac04d077a186412a4321807a0c84197c55500d50c8670881ff06420f143ae857a864307fc428885d040610243c688570ede3da44478f6c860b27dc2bd42ff92423bd20a2c047132100f601e8bcb007a189c190806b0bea05141ed82ff07be1ab47078d1d109a04ac182800b019a15ec01c811d10f6153420284df129e3c2a01ec627007a0c8410081e91dfe383477985a7082a3bf42f88a4712090c8638881f3833a15ea01ec62700d600f40f982ef8ef6346a0f9c03d00d607cc2bd8053063a346a0f9c44b008e15347f88fef098a01d677e807709c100f6035803d00ea014c80889c080eb15ec01e806b03d201d4808856d19de35a4282832f040610141068d6680eb15340268e0f1e1a34746ae812b040607cc3d984051e0e08342ed8f0a807b01ac225803d00a623ac15682cb063a080c1908d26807b112c2bd854d1fde3fc4262803d0f3e10ea01ec0470af61534225805707b607a4005832f063a386425a803d025626d41018405083e1ad4863838700ea2dec17985cd05de08a433f86448f3f184431846278c4e3bd4100806b0e2215ec36d86c9808a1552313d01b00d6189c3b3857a8c4f01ac3138437009e357a313c13900ae3bd470886c910a2189a364cd1f00ae07a419786b3080a27cc78b46278fee10dc77a8d1f000a0f6c3e5812b11d1179647c825881db41ec076874a8abb2abc219443585ca3c62122c0471a8907b60c5825c825f1c44035812f1ab6) (ReplayFast.packedGroup 6 0x252c684402f85c600ba23bcf151ca63ccc798847b096d0f86162800886b7112c21c42698c8e185450e41af8aa20f8208dc6131daa0d6c76940b9808a00b2004c009097900461a480b88013004405085f1001101ae77a8f170fde347a004c0090a5e0044282806b1dea0b9478d85e91e2901ae004852f001200440d7806b0236387a035c50505ca01aa0d7c0111dea1414175806b8012004478a8fd5100620047c788230a6a3e1403882ad0d0a1ee46af4031849618f2004c5f100d6004400482691f2617e429d80311d62366c7598e85035e3ad41f08b170bd106be00885010bf23a1425f84c51b3609443bc8d130c7206ba018c06b0bf200440188ee303e6080c50e86de806301ac0048f930a7617e413480110062378c23b8dad1bca0f84309891e806301ac0048501097e13142fc801104d200c431c87e11e363c643098915091500c603580090bf209a4008813d0062259c7734031801201ac0d6900105b6140425f84c50bf2004401885e7080610141f6884b10a23e3c4228fd51dd100c600485010bf212fc26281af03e614040088d191f6e171c772400980223a440048011014100262fc801100d6002431c80311bbe36046d68de50c2611fa018c0111e2a004401885551c1100c60088f1b09c23b2a004c0111d2204f400885f900121edc09e80490bea3dac0188ee6801317e400885311bbe360423b8dad1bca0bac309890910ee33f40208009119d14c62fc80110a6214ca2aac9bd0e0514ce0248a1d005914c600881f31d9502e605c88a68a5707cc78d406b8be2004477a806b097b00446dc406b80d60044748406b8a0a01ac0f485f5002212f2282c01109ff17e476544f59c7a148c6ab44ef8c2621da270c2eb0bd1136e7d5802c897b28742e187891d961eb478a44b786922dca25ac0491b7111de6d681f31b350e0e1c18b7c882f424c2e084c2823717e408d43c581022f04194438387060c721c6c2e502850e0e26b811505ae0e0c07d432b89ae072218dc5f91da90a961a38eda80230c6c1528041000e00441ed431b93b617d41e285f10636012c152832b03d225cc30a811b071a38cc20b8f4e871b185423b838d1c4111de30a82e508ee292208dcf930abe14045ee811b097e004c0d7812d01d204da23bc04b18ee23840fe8141055a200c0f28b71001a349220bc2e311423cc21c6c2eb0719020e0418532871b0504401838c826f079409b81e6878b14bc15243bd8a02130c1de84be874b070c1f6431b8be20c6a1c6ca431f110c6e025847b005905ae0f2816b03cd0a96195831b03e6365c2f8832b06360e3431c81ad054a0e94152838d063618e40d6832b03e612c41f88dfd0fd2400429d82db0ee50e960f98e010a02400425f82db098a2c0c39e8d14854b0cac18d838d0c720a940c4804b0cf61ea41d280858be202121c6c5f507190e96025847311b10e3619585f1063607cc025838d074a38147618f930c2a13fa1d2c1f31d1a012c17283a4871b0cac2f8831b03e6012c1c682eb074b228474b438d9d4611dc761427184e20e341b0831f0bc90c6e2fa84171b2e105c6e184170be20c6c25a83c5086e0cac2e189490ff212dc2808f93097e14ec26284bd074a0f6c1ee8cf6897b06b423844b7865607a46c38cf5040620a40ea8405055a21b225ac4170be210dc195847f85d6244a20bc5f1082e25cc30a86171efd105e19585f1063611ec3818e97082e3a7223dc6150c2e3cca238c5011f2612fc61f873d022d116630b8f3886370c6c44484591b6a17c4238845986360cac23f85f108b236946d08da708f61d041728f9d0a6a10447ff84eb09be1ae436a8329055a1a9438e84c30a760ec222cc32b08b2123c25a4459902e116225acd851b1636247db82e509be1042255c4d71f8d11fe18d832b0be211fc025820318ee00b44de848f8a023eda23bc25101c90c6e19581e90be217d423b8a550b86163c3c48895091e374c6ea8d991ba2373c36b82030636182c5f284df080a35f425f8505098a1aac67c448f8be211c423bc5f50be20cac23b8459091e36946d08da31b4e11ec172835a891f1e243fc832b0406075415b8bed1bdd11de2fa85f108ee11fe4b9847b8c2a185c76244778096080c4b4802d0c2e3dfc4878f7c88e329544b9445b93da155a22cc7810b86185c6f6444d808e0c0a21dc6171d3910de30b8a82883f22fc6cf441788e6094424543818a361b1217dc2f105f60a0c1ef838110390f6e023804b1a850f5615485ad05550f1626b8fb709ea21ec16589ac877b131429d83a58de6163c2338fa71fc2100a1c8c20b082a24121bac6171dad0d6e3a083ce865717e4195432f8c2e3c02195cda906862122037c06f0e4d0b662f88e8885ab0b9c4c4832283ff112c0ff42b5891e13ba158c04310290236028808c855f0ce42ee4283a08a168a08bc5a9022d0a06026898684f312f416a41ff8c2e0e920f9c1cf0079020e1958082833b17e476d41058a9a1bca065c2e506520c3420083cf01020ad415883910b3e08143b14085807a3a5a03ec03d1d350166749803d80d6032c01e80851c2203b40358085019600f470887610af6016480881e91abe347c022812b00161acc34186b5080a3e9c4a84059802a01f4035803d202201646af4085820a00f603e806b012200f40368085033a07fa042c1f3007a032c101807d010a)) (q (ReplayFast.packedGroup 6 0x6743bf85570282368a07acea1068e366206dc5f90f1e04e407a80090c2a3afc39884a9063a020c06d40f58f1e1534026858f0dd61bf407a8fa7098a0f9c3808077083d067630a8e96820315340f981010bf20a946d5410183e6153402685f90f1e04042be81179b660d1c777410183e60bac07ac6f30dfa131403b8eed08e636c206ac0091d9901f60048e9303e600be0048768805717c40158009009a00bc03e80d51e9a04043d7407d809a3d144e58e9e805f002409c807d0a9a023c01782671c66380426582b721d100be2a68615005e1dfc0f98e0280fb013409c800900fa3ae41338e2d12e23dca03ec04d0c2a21dc0048e92805f153402681390012185437985f908e603d2015c009005e07cc015861500fa3a82015c1f30aea3fcc0158ea11b32040c74f402b83e600ac03ece01011e3ae2015c5751fe614d47c781f3027201f47e78911005501f66d281031d7500ae026802b146a1534047872a805f00bc30a8611033a04e4004807d095217e403b833f1dd6382c77884c5121901f64e78f6e805f155c09c80090bf2050407a402b9b3a3ae42158eb6801300bc28084bf001203c4015802f0a0212fc261807d022d00ae0178501098612fc2c0807d001200ac12c4117822e30fa015c02f0a02002483d8635026200ac44d4259987e06ac23840f1833e014c47b407d805e14042fa85f9097e131403e80f11e2e3b2c78c83f703e6347c15c8e9081e300bc2808bdd001203c45ce828100fa0ae425f84c5098614ec2fc85f50be2096418986151e623cbc1fb8d24862703c4004802f0a022f745ce82810779096676882591aad03c603e802f0a0212fc26280090bea17c407881f31d2e3a6c74c861507ee093c6878b111aa50ae629782b881e317c42fc80f105d7185476842b9805e17d442040f1805e14045ee813d009a0ef203ec48f005f17d401780f10012404415c807d1e323a6c6b48f390c2e24a215cc0f10635092678c8199808e35a2017c52f005d05de2f8847a8213011c6ab40f1805e14bc2f8832303d2092407885cd0ec21f1c0cc81770bcd03c6124802f0012404419182b9098612fc08b84d108fa0f9420180f10ad607cc18f40f180a603c4084816105510ae626f800920220c8c18f81f305d60ae423d89288333176400490110f8e13545b783ef0b0e001424d41778bb200bc00490110f8e13545b78587093600140bb875705561c1c0cc835f01520f2c06e4177902605dc07b82bf06260f2c1d380dd01510d862fc8d168647092419185f91a2e355c28a8eca8647404400442b99e36384415c8f1485d735ac6a28d6505730bac20842498492002458882b9063f354c7488843049d0ae60f9800916220fc415c8269063e2914243431f805e00240f981e90cb20ab415382a9073e0c4c1e882c506bd0bbe3268d6a8573170c3c482b912522d9470842b996ca3512124c5f904923b2a127c44b038a300436942498bf2092474185f10ce63b42124c0090bf208765888d56823708243f640e58df61e842ab402f8be200ba035c43b1d2100be0178e0d005e3bec01780e500d6002483d8eff05d6046c0f787890f023bd208dc2090406346c0068e8c81cb01ac01780091c923bfc17580e51dfa21c477a87770eba0bba072c06b005e3bfc1758e49118e087468d811b1e0213bc072421d843a2dc208dc1f301cb0e0c746406b8bf23b1c017c02f1c2e00bc70d806b005e0394004907b1c2218543c08789101634142b6800d125237f2072c02f0bf2381a035c02f1c3617e4703806b05ca38643f780091c2218543bb84011f62137c261856d0a762c22035c2e51be2384430a8781061a1e241a4880b1c3a34140f983831bf900be2fc802f00123b44798806b1e5e1d343f78e971a4a003483d88fd1ca60b8c78a8071009a1fd40a18d650452112c4e1809b8ffe1a0a035cf311da20b8c0358f15013611ec1f084bc8137026c08d406b9ca611dc78a804d005a263c3e1402f801200bc02982b90bf201ac76a8f350e9a3ff474d406b8bf200bc15c80e5049209a41738009058a12f40354249801241ec0f9811b0c2a01ac0068e90823730ac2628bdd09be0b9c19183a50c060202072c2e71da6046c5ee84df1d9618542e5402f857217e407282491daa395c79c8613005d092615c85f901ca0b9c08d824904d23c6c25b8e4c84930b9c30a824901aa1d041e78e548237046c76b40e581ca3c6411fc0d51cad039637882e7047e07cc1248f171c9a3a4436b806b001a23f403887f51abe01143ae80e511ba195435c424985ce18547e780810b3614d4194831f0e0a3e3c1b08a8f1682093c12480d518be04fa11fced31c7a3b2c0048615009a172c26f9011098612fc11f8d5688ff1d04386433d84321c9a15cc5f9067a0ae4134809b97ba159404d807085730f8415c847f1daa3c6417184bc88ff0b9c23f848b05ce12f629a802d01023e3c023820316e233bc4648d0e88ff345c76b8415074a2f8c20842b997ba159461584df098a0ae476a8d2905c62c0a15cc2e716e6166c19f88db05710cf619e8071131e09a219ec5f9067a11fc76a8e571e3234a4026820918ed11fe173847f0aa63b2c245c94b1a3d0cf62fc833d022a135c7db88fb09f621d219ec33d1daa07cc74d8383801a00248088382867b0b9c00487610016135c80886b506520cf454c447f9c7a) (q (ReplayFast.packedGroup 6 0xbae26588cc85c3016474342558086095216ec5a90ace175c28442c18b62071a15ac40b032d037e83d819f11061d2c1bc835d073e037a152c4c121c6130a14cce9712ae3a4213cc2c1054d00960cf8024826311d429240258232048409880250dda1422133c19f1766238a12ec5030985059e13c85110b6a059a12cc30110f5095605a90030d1d08be0238d52843711d460b41f58f8219020dfc00b0cdd06d620481978e4a137c25f84c50749062e23a80490035060614388aa8217042c1bd41578b9e37f2092c47504a21faa042c4c5085900f604281f3005e0fc40ab803d1e72248426382010c2e152c2c789090aae166c3f687971f7e0b8417182dd10fe23c41088b4919460acc14c826f0d3e1c242cf84f311161f3445e8125037e007201ec1f3052e00f46a086170a96155c7d881411612165468141778c2e34aa0abc2e502ae08042bc890917da0acc30a861110061fec3cd88511f7e225405f415785ca07cc14b803d110e012c026804702ae185c489415792c6148c67941018a9a18543be4085810a04042fc8d57082a43c442885f10eee3b42080c02f0bf2015c80884f51b5215fc42440bf8416105452890e50042182405f822f032d021614b803d06c100be0048e93001202140178ecd001207cc51081011ac2011c43b410180120a5c01e8d210202404447f410182c6040411483b6820307d43c1825c810b02142f8800901eb28fc2a9402f83d200ba06dc0f51dea00ae07a802b001a001c0208255005900ae07a810107e200ac0ab8177008e036c22583731d1a07cc780417787ba356a0abc15512c9040607a85f91d8d03d601e802b1c9a040407a800d07ba001c02080531abe36e42fa84350001045e0958e10820300f4748803d0056393407a83dd001641ec0508db91352357a07ac03d09fd02ee0aa8e52810b00241f8815511a5020e0aa861e807b00f4042808302ee0f742ab8141063a01040298dc50176350a01ec009010a0f7401e80f5001a001c029810081eb00f4004808507ba07a46b0811702fd0216041803d005603d4497808481eb05540ab4083807a020c006800701ea014c0c0818b0c2a18442e2800d000e0f740208921098a132c4ce800105ca40720c5c00d09b50606004800d000e014c1ee81019b76358400489d3125903d6015803d01060fc44858085801a170c2fa82b91cad020e01e81f3005638e404186150109020e0f98557001641ec0a08d96807b17e401e80828177112c1b9403d87ba002c18e907b008236a46ab844b0be200f476840838bf200ac71e407581f206d4079402b805601d477a400180022f0415d40758302086c0c5807500563a440418f170bea01d4047802b1c223c6407a859081073a4400680070082023c70881e90272020c50e8f1b0bde0d2478c88a705ca28c4412838f0fae2b740a74083801217c42fa807102021cc429d808301761c4c1a68120831700ac0c0821b03e617c450e41818302086c03a808f00563844748818b0f46137c2fa85908317003409c8f17031602842f88f150b86209c29a8f8f00123f3c51a8bc5067e36e415684a92022079c7898d5f0452114c36e421b805613fa0c5cf1b06923f3c0504181913a00ac6dc813396221afc43b40f585ca137c099407580560024788403d88e61612015c5f1007a00ac07a8a470a9a1dfc026877b08960b241b984c500ea3c02081c203120903d606d803d8be200f407a854d00562c4408186150f8611ec6b2844b0301040e0068007162217e42fa808f0a9a013409c85570dd621fc22584bb04363512080c18b00ee1cc41568a32807b17c42fc85530c2a11ec74b803d1da103d62f8802b01ea040c0048a3f0bf2003430d804d1d9a17d408085570b3623f465083371e46112c42888db05ca071434c86eb08720fac26285411e4a0ad44d88144820717c408141179442016476641038bf200242a9861504ce016477540f58be2002407a804d1e3a11243d9855704fa10e429d885108ce0fac20284030bea3c9478f80bb0e3a18b2080c0090e7100ae0158103022e0a942f88139001a001c08085f9148e09642a6877f0e020b5c6e842a5822e040c2f882a485b3184477c42a585b217e415242d98c2a18447a442a593a21c0412cc54d04b236aa08bc0db020717d409c802b001a0a940038101020617e408b85f105b1086e26f821a85b31854156854d05ae3cc479784cb21d1045e09c80070202045c156854d0efe1c0416b89191bdd045e09c8007020215342f8877f05ae045a0c5c077031612a215cc82715790a962fa81030bf200ac152878f1b790a96152800d0be21e3c15c82e50f860f1215cc57f1ef10a963c78ece820717d408142678c2e18547ba4103827200ac0068009000e17e4133810301aa050c11d80548207040c06a4267801201f4004800d01aa0f14081c2e51e450406342805481eb18543088f6e80fb184478e402b801200ac03e85a10bf2040408185f101e9040e0818617009a099c6d586fd04060dcc3bf83e7120a3742133c70104b317c41524103809a37540018869020617c47a8410180123b647a38dcb0c2e1c0206dc0091ded01f62fa85f901b6185c1a4833300fa36547e78da480fb185c3808e8b00fa0b6206dc02b0bf23a742b786490ade0dd40a0880313b23ce203ec47307c500ae2fa85f100fa00ac2a6810101b6) (ReplayFast.packedGroup 6 0x7f402e8e1081173bd42f980250012022c0fc80c7056e170c4138f1b0fca39341dc8766818f07e4012800901163c5c7818f1b1e323c542ba8fff076a131426084bf0a760c6c47d40b9833e0592045c2991d4901962f98071004a00247818025056a155c4288f131a3e2c443c68d5e80bf070c87240258bf2009201fc54d0a4100962f9805f1e0a3c7c05c80250bee3c8c788846b12861ddc690885d007e076c709403fa08a27ac2b8834f007d017e2f980250bee01940c080b90116017c7848f0d1e163c0c30a87770f02166c43f87f91152031c1ea8e0f06b213a445c8e4a811700942fb8065030202e47848f0d1e0e09ac37d8fdf1f7e3c0c0638e0f09d222e417c814d11d60f74156808a818f41144f58571069e0ab401f808b8a163472032c5f3004a17dc0c080b900ca017c0458f311e6a031c70d872f1e31031e2fb904513d615c41a782ad007e34a4053c20b03c1022e05c802500ca060404584e500be07a4053835d018e04bc7088f170267132c551412f8a3e2922063c4e50aae21fc45c8132814f017c2fb88eb055a0b14063818f04ce2a8c524408b89ca02e4012806500be41140c081e913d626fc2b8834f055a0d74045812f007f0c042fb8215042e0f7c0fd833516c604740d580a7007d04be0638615009a0662063c6a91a3d022e2ab887f04c5019601285f7017201c40638f311e32155c0328fb11c36022c4df82f8818f02e40128071018e166c46d855710fe13940f4812f04b1098e27281e9137e09661ae88b90a7a132c78b40c7a08a193c12d82590aae21fc42e859b09ca07a4131835d11722a2c68f802d018e0c42131d08706b20b6c27e41a5a02235920ccc1b91a4904be843835905b61af439f89e080bf17dc2ed40258be6009478280251e3e3c4430a846b0cd6155c6b0885d0d820c8a012c5f3004a3bcc012812f148e017c0cc8efd09961e520ccca47017201dc262853d127904be0128ef480bf17cc0128ef3004a3bd477d8ef908d6017c42e8fb104c6356c58886c11a3500962f980b9025e15ec0d2854d033200947848615050a1dfc78542859e1218542a6894c834b0094781412f8be617dc05c802503323c0c7478f091e1a18540d28f0b056e0a14194833f05b60b9c707812f1105069603b84c50e621bf4807853b0886240c56987510c7906662f980251e063c24808814d9e0e1d1433b8d5c804b0de4012814d033217dc2f980b90af601342a681a501fe3cc479784e50dae0adc1c441a5817201dc26281a4833317dc2f98053029a00941bc80b9034a131403b8267063a0662133c61510dd06662ab885d070600b429188b7033106961da8615024e3cc20c7c55710ba0e0c032846b034905362fb814c81cf131426580e6829b009405c8f19029a04a478b414d80ee1314093413389ca14f43d189071e2d04be2b18266804b17cc2fb807106f202e4012857b029a04bc099414d80e20534097c54d009a04bc07f8f30829b347c78c84e5115900960388379017205341608b110aae21fc7d8855d004a05fc6b2402580a611ac16e83130a76067c441818f06a241ec17b80248583166c4118f131e32139429e83bb098a3c5c40d82d51c21053609c833700e202e4378814d0aae21741c1852308d6155c43f8fb10aba0b7429d831311060cfc18682db05810e0e79889011a490c4e70a82631a890b761c784ba829b01c464c8d1f1e321394097853d0aae128c42e851d081a0ff42cb814c8583099c16088e281bb139445740b985ba037480883131c9e02e46b042dd8bf217cc06e81e905ba020c787901106f73c0c1ad8d5c85bb07e406e81e905ba0dec808831100590dee72681550ad2246a16ec0dd06f60b72199ca0f1ca50c9681f80728623013435f42dd82aa39ea06ec5f901ba0b7418983111e090c4e2f98a2c862305ec2fb82c51c2634844048f2285bb148c0c082dd0be63c0c6ae8f09008e272a16ec0dd0a460b140bd82dd0be617dc0fc831109ce0c4c1928a631ac90c96225804706490c4e68f88091e310c462fb833285bb17cc0fc82dd03f20c4478d866b1e650c466bb872f1ae90b767158d490cd638d2143d0e51a3906062f9838282db3bdc0178f1081bb17e42f980dd0a4628846b08f111e3e19ac78240dd8bf2014c18e80dc81bf0cbc77a40dd8bee03742f98efb1de6037c3098f0081bf14d47cc8d1b12023bfa06ec053063a148c06e85f31e1217cc06f80dd02da14ec2f98e170d9a102c692416d844e05b42b385d90301037e06f80dd0be63c240fc8e170a6a139c7cc8269951634920fcc47b143903762fb80dc834b1b0468240dd80a60c7406e416d8d6e0c4a06ec16d0a7609a40fc864700a6148c11385670bb21adc0d280dd050e02ac0c382dd0aae21fc2a4833281bb1adc06e80ad07b20a4418881fa844f16ac0e3416d80a60c740fc816d030e0b7413486470666139c392416d80a618740b683c907960e7c130822685bb191c5328e0f0b363c3427482e7130107e62fb864700a6001c06f82dd11c607e437f84ad0d6e159a1c7c4e508d60664220438385323a3a1bdcf1b088e3cca1bcc5f305310d860aa873486bb055449c434d926602ba199ce111c36387452e8e16831f096c0c7432396223482113c22703f503762ec86b701ba02b218fc2ed0c81039630a80e486371c741d843138b56159a0c0c1810dfd))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe18082ab098605840ee40fd81fa385c07e80e50032024c0988639137a051426f84c30a76384402580fe8263024c00c80e501fa06b40988180828b106c26941318262385c180857103ba0ab426f86a909323492098c049028a077426f8130828b229470840fd8bee0394049801901fa051431c8f1903f206620a2c0fd01ca062c79840fd81ca0064276814508da22d442d870501fa13b423d898281fb002424284ed01fa024c31c9045082e060423c81890e522b2c56082db0d620a9c47a8ac6828b0394276801902e613b404986390302012409840e58be600640a2800901c907360048e0e828b033c00cc0191b7617cc00c8f11147e25d200cc1cd03c2075c00c81450ad2371200cc01903ae07840e681450be6024c2938553030226fc2718d84803307840eb8019039a051200cc43305a21084218801883c307340f041d79b7207362fb81cd0be607b20b9cf1b02e63c520e6c1d709ca0a742f981d709ca1ab478a81cd08ea07e403880e719b9075e2f981d68317395c204818a84572914708421b88b23c620f6cf3106863c62098c29d02623c520e6c983039905de0bb8d1e83c317e46db41d78bf20394781410790a6217c08341d59d22031e3088e948127031c0498378839b155c42e8f151e32086c78841c79abe18546b240938be6031c0498527038736fc4b78db8838343dc1f640dd91b60cfc06e416788da19b2049c5f3012621cc0b380c7037b000c42984090fba025a0b3c09310e6031c0de800310be059c78f41bd8006217c24441a580fa3c420b3c85702cd065e16c8ef4814f291c77a4093812636d406380a708da012c04981c0831f21ac77b40a781263bd2052c8d51dfd024e0c78093014e029406381a50f7633dc20581970be610da0d2c1a519ee0f042ab885110ba00b420586c108520faa0d2ccf71b7624842628937080d063e6dc8093818e063c0c98092833311b402589771305064e025868f1f321a0c7d3846d053a137c261853b14f61bca0c7c0c70126012c236818f0f6a34820c7c04b13aa1a3c7cc87230be6059e2fb8f308127031c0498d1f0be63c5450e8166827f010c6af4093818e029c09f8d1f005a155c42e879b0125059e2ab885d031d024e105840f0042024c1fc413f9a3e103c2f9813e811b023414882de827f3c54038847500ee131424840a7827e029c05280c71b8236e40b383b919ed059e15b861719ee37145ee84df0d5104fe0638167014a029c0c982b7009604e41f8897302821dac52c82bb0c2e209404f827706320a743b684df06c60e2c5ee813e8327031c0b380a7009622940cc41678386031c0528f171a3e0fc4323818f1f32217429a81931439029e06380a71b72059c4a18cf6814f031c052813907e207a4053804b08da050441281a5056e25cc3b68b1d0ed629644ea86170c22027c1c5827706c60c641a588371066203c40c883b045a095c12a8bfa834b012c0de40a79e2e3c440538d1e83271bc415b81390fee20940eb81d50eda2c7413b838b06c60c641a5809f032504fe660813e814f0adc05340a5814a392405281a51b6907063da8d1a834b02940248d1b018e06942f98efa834b11d43da40a5814a031c6dc8cf70cce224c0b3c5f31b7d05162fb8dc2814b031c0c081c1014a09cc4348145038e059c0d28d2a838f069468f414590a6217c0e3848910b2102c46585f3117e131431940a58382031c0c080490bda1f5439d882504e621a44408145039a059c0528f24839b3c4478d808f02a238420a2c1810d1a09cc429885f038e0294690840b119622fc2628144838f347c0c781c38be63c520e0c0c70302070402481c7039a272c0e141cd84f6347a0e3c0491e2e349c4498198838717cc39d87f70a6e34920e0c0c703021cec412827310a6220402483f1013e06f415b876d163a1dac52c8345068209dc18c81c11e223484650840b20b243c445f904e83831ebc4f9840b1a3d06f678b85c91a4d0696024827a833317cc797418f88ea1b020c0c1e90af6393409e81550be6246c1b08d910ba639ea00dc4270035059e236818c82cb1f544118164818f17e46db80c70bf23c0c537897282cb3f7c0a8405b882a1e6c428802100b643920a8c3490a9e1974150825f02a1053610584150aae170c2c788510ff22254338412f91322f22063c0c708c503961a18f08818f031c01a40d380863582063c5f9018e034c6db8f051aba3c0c02589230cf63fcc07285231c9503961b287f30b65034e2fc8db7008603940698d1c81cb031c782800b1b6e010c781844b045607b2069c1cd15f5031e06380cf80123c0a063c5f7018e00242f98f091e1a36dc30a80e5068e3c1c29d898f098206f478540c78012012c6db40ab8bee0172032cb4704d101762f98065004a017400480ab1e12185449480d2815700940048e8e80cb17cc02e806516220b14140897a80f31d843af80cf0d350196012806500ba01e409e804d015609ec69240ab80ba00940328079027a022e02688a480f300940048bdd185641ec076852900a614440b385b50b6202ac03c81c680cb17cc02e847b004a0024032859b11e23c347878f09011604f43c9847e811700248088d5d0aae2144004844b058a0a1a032c05d08f6155c428896f0382069202ecef5004a01940458e9100123c64781898f1e2e0adc36b87e71a3e2c4420488c50f56) (ReplayFast.packedGroup 6 0x78c17683090bde041479784cb04120a2448b8d24820b07f430a8409041204140d484991a3d041600982591a4e33dc26584f681ef17bc07b8f2f0996248478a40f78c2a039c20483ed01ee124203ac0d100ea01ee2f78a3f1e2101d6009809d03ca07f434280d100ea01ec70c84090bde132c2488e170ede03de32588e7109501d600981e503d2041409b8223067201d427c811c80f70b8c0f7880310021efc43f882309ce043c086807b09760a840c38123098a14ec19f80f70e3221f41c3414783520462082c01303ce08e434290eb02560bb407980f917520684184858d03461372068c1e9013a034408d86f1013e041208dc26d05ae1cc403b86a509b228cc1df4105802614d42e1858f11fa3e647c78899104e3e9c44b8b130cda10242ce8105055a046c10382050412051c7918f2105ca1b5c1e78695053612bc302414789be13947c28e1b154a34a208dc40917da182c3048f231e6a146414f84cb178e16fc1b3815a820b07940fe8bed1e461dbc79a40d1813a004c06882ad05ae0b342e1858f11fa209c44b810503fa078c17689550eaa1c5438e87250412137c08d8e131a420c245b5411b9f0a2f1c16d8e1916d6349a082c53511321ab404087ed0bde0b6c33684090e4a182426f86510fbe2dac7978f1f1a4a132c22d40d1802607940fe86ad11fa02043f685ef0209027604e8269013a034408d801304cd046e13681fd16fa08a416b8f070a6a15d444c889f023617bc377411b8c5e181c38e88ec813b034408d81c3034a027479586111e31046e13681fd05ae004c040855711fa0b6c172811b0bde386c20487250046137c5b58d2882371fb4040810585b614d444c85570cda102439280230c12137c32887df16d63492068c10504d2041406885350b1e3e3c44b8f0b1e0a051c786880b105e315c68e8e0f055a04ac13f87b0820b034408281a5013a046a082c0d1020a191c29a8f990de2027c0b38f2301963c820b3c85702373cd47958f190812046a0a5cdc302ce3c62082c0d105760412068c17302960344808814702e705cc0e1c5ef00e101864bd806108a63c4a0b9c0d10bde40442c78fa702e605fc3c68f1282e735944b78d5e829717bc35041479aba3c2c78382eb1e0903462f780d10539046e26583e8820b070c0b3817281a317bc08d801300e2170c41380d103fa07940f182ad059a052c16740d180e2170c413801311fa046c3f6808105b604140a3823101a1051e8758013028e079c15682d307be052e3aa82c8828f0b3c11b8755028e0e8c24c814a828f124c38d410580260a1483180710a6a3e3c0828cc904c6154c729411b8bde08640a390eb0235086603885751fe614d47c7801311fa07f410c825904be384210cc07104ae059c131414780e2163c7d385c3104e004c47e81e90fda046c1688219028e0f7c120875503ce0ab41644147878e051a168c01304b21f6c6a2878d1c5d046e12b807112e6046a0a3c01305a6433c0f3813702d6051c2668fcb01e604d426e85810e310b264aa8b88853b0a747814285850a3c42021cdb71e1a3574172804300010b060008d608577004c15880710aa6170c29a88fd078a0ae47cc8e1b05b63cc472b8629168d0ac678c8f171e220a962658a9e853b36dc784842b1e0d0a1678e89371a4109f64ee8d1e84ef17c4038426b85ca43ac78582b90286237c17689b109be13a47078b6b07522cf2134cf070c223c0a133c9351e19098e6dc8f150a72347a12fce1708d60c4a12cc65b03c5095e09f89a11b7d05ce0b98f12820b36e46df8d8f0cce11ac08241619e2a1514708411b8236155c193816084ab357c1588d1e84a313b470841f1809a3a4208dcd3902363d9a0eec1dd063907b605a87430f7907ae2f88a6e83c33c546648db883bb0cb40df41d7864236d20d6cfe7062a3c6a0c5ce0f1e163c142868f0c831317bc10d418186220a04726413f87b604fc6dc41739e060c9c78a416d90062094548411b84a2046a0b0c7b91ae5055e004816c828b011c164411f827a0d82084c009054903860848eca81bb00242f5403d839e00f2062c04d096902ae055803480bb017401a4019839e0062012c0250069012e34b81068043365c0108e8f1d22210c4b94021818a3a4c0108e9101c203f42368145023e012c236848d01b905160ea811f879a3a6a06ec27d1d81027617282f510ae207c43c885b01ba229a010c021018a00d417080351d06008404e8e9101fa3a647468e9b09ca1c8c42d86d71fbe236c35d88b906090276748846d01fa3a640f88e9a804303140a28e92803f137c16d86830f2e19ec3d480b502ae0fcc010801f03d6048c08f809c82af0b6c02186830f2e02d412a884703d6061c561801c828b3a44070c46d0096038474e40e5881e1f8a062c0091d1e03f4062803500123a0c74d8e9108da10243de885510be3e9c3c490f117da202c6a981fd1a1e148c09e85e302ad0316072803500123a0c74d8e911d1a18e409e84090f7a031442a8dfd0216225474c8bc903fa08242e78d0e8263134435a40fd8bde0a62072c06b0369024e3c481068023012400840358be6006414c803480330394049801901fa18e432480091b6e36e415a892919ee0f746a140fd8032039407e85f31b7236fc07fc667114903f60048db681cb17cc049801901ca04c431c80fd03f203fc26f898302e5)) (q (ReplayFast.packedGroup 6 0x112c41c407580ea000403d80131f56185c016407b96fa08a416b802b002601ec6b540759dea00041368b7d05160b5c0158013010e175411c8075010a3bd203ac1fd03d2060403a8ba918ee045a043cf111dea357c0158f1b002602942cd85570f7236e483d818102ca3932042c26d03fa004c7d584970dc2200c28b907b03c101f60428fc6800314bc000802b010e01f45108ef701261a1415685c3104e1f94045409380fa3c4404380011e3a1124788808d8872022e4648e4e80fb021c000801300fa022c2a58617011a1dfc77e408d8d0a0ab405b823b0a96185c3fa877f1c32155c2e1832910fe209c16d8ca30fca137c72a8b6b11c60232045c54b0c2e0cdc045818f0df9022e30b855710fe15d47f9858f1f4e170c2a586fd11fa1dfc65184c919663ca4224839907d60ae404c407d810e000403c8f171dea132c03e8685055a0db4726801320c6000203ecef5099600ac2ea8f1307ae1bf4726853b00f9021e0158f251e36248c79b407d82f2014455388d080f3004c169823703cd000629780011dfa00ac7808ef50d263bda000c001005601e4015807d144235840bf8f1080fb004c49184cb1e06036c7d5869d1a3d0006015800100f3286479b8f211e2e359c2258830800300ac0008a211ac23c4422587168003132c000802b12423c6c03e818100f204cc70840798996004c03c82890ede137c0e588e3055a141a03ed07d10a61dba000c02b027e00045108d611b763c4400fc46d05d1000609f802b0002350c6b580871abd0006265802b00260c0c1e1907d0c4236e4440822b000226e416d84df003e2dac0bb40799106014c0cf80b902fa159c2d48b3d044d01ce56f836a805714bc015406581262dc2030c20903d9010e26b8890805707a401580650bde022c00480611de63c0c7868f0b05ca1b5c0218c2b17ba131426f85230d76357446e844b1731010e01580090bde3c340f4808b1e161fbc68e8f030c8e1bc40098e4b009a01cc1348043162235742258013071a270c114809a80873c34021823b071901ce004809f01950186015806503d217bc04580130142018477a81971dfa3bfc36b80950812383403c885516260fe426f8427097e001c262866307ee0ab468d81e701a601ca03ccfa7112a43c45e489fd1ab5018601584b303d200ac2f7808b0ec2002400980e70c2203dc03080ff1caa395c04a80e51be23424278875f2022001c03c867d00fa07d207fc04d12f5018644680612022358a07bc02b0bde039c00980f70c46370c1c689250476350a07bc02b0bde039c308801308121ef442a885b10be3e9c411878921e22a4407b8bbf0bde1d8470d8d6909e21d7c11d867d08ae190207bc85f0f12216c4118bbf1e55039e0f4808b0012004c78b8f19012a03941728e111a3e050c18e85cf03b201ca050c02b00ca17bc32386f10a6a155c7cc885101a6028477a819907f6075a069cbdd09be2c4a050c1e90116155c42885351f320ad4004809f0142066407380d31a120fec4b040e79b82032c0a540d3802601341e2869105ca40446b440a19e2e032c78c408b89ae3edc16b86a703921dd483b407d80120c942e740658056002400981e900ca3bcc7848f030c2a155c47e8fb11c1e17ec12e853b1612213c6ae90111b6d01960158065014e12cc03e90110302071c123804b1c9901f6293807d0cce25ea03ece4d1e2a03140b08409024a16ec68f4065805600240f485fb002614d47cc807d17ba034c26f850300c901f603e80a10a6a3e6404580ff091236e2032c2c500ca0292069cbdd09be14d47cc8523011604fc45284d31b71029677a88fd1c210286588809d83020f0a045cdbf03323c5203ec2b51a4a347c0458d08808b0254791402b8a5e01140158ef6808b14bc022802b03d201f477c85f50236063c17f407d802601f4724907b1b6a027430687a6813b155c0a08ef480fb1e3c77a40458a5e00ac779807d008a00ac20487cf1df602744928d5a813b102434280b705ae07f477e85ef014901f6022802b1de600ac3e88ef8808b3bd4015c09d01ce004c050802b1f3e23fc0228685055a270c791404580263e7c03e88ff005900ae0f480450142004c073809d01a641ec07b811b052e00ac6908f230fde3c8207bcd611e3a393c34b857681a7039c6dd80e70142004c79182e501a60b02073c045013a004c7d580e7005a185449084c5099601dc2f88f2e81cf3eac13b802c814317d4022402384121054011409d808a004c0038041052e036c13e80a080f7112c023816f0d0501d61578224808b011478281e9013a01d408d804500263c3478587ef04d6347203ac045013a004c0f48f0500ea2df413682d70e6211bc11982390d4a1b9439683bf0eaa1c5428383a306a212644b58e4a80eb01147828f0b099624847814045813a01140f4811b002601d47918f21081201ec05b81fd01a32fb46738bc880f703446b0407583d2046c009807b0476050c172807480f7004c03d80d1924a0ac203dcd69054a359a03acf35099624841584045813a004c0f4807516fa09b416b873100ee08ec11c81fd0d4a131426c872d077e1d5422287150a760cfc28383570746126403d8e4f1ac2384c0228c7680f712e449388811a8a1a5c6f8407581a2027403a807b055a03dc08288d7155e039a082ce190996248470840f7859a004c07b81fd016e) (ReplayFast.packedGroup 6 0x40f986f1013a01941c280011d2a008438f9011045d01960f98001052e055c00480be807b000430b8615007a07cc032838501390196000803d03e60754052803d03e6000414c8e93131e271c0008e9908120fc4010829703d20b9403287ab1a1e37f400582c5162204ac10f40a5807a029425881f3000202fe3e28920814b07cc00080c6807b0004035803d0c2e3c3c48e82bc807b11ec30b80a50bde00f2052c0011d39026e3088ece802f02fc04d820303e617c40528017144224142048f04817f026c0008e93014b029404d80010bde3a6c05f80a50136005c2f781f30436102408140bf814a17c453840a5813617c432380a50182027410180cb1de60b943fe8bed049a244c15988030ff60104307879b10a23efc44a80bf0879032e38181f314dd03060008e8e814b026c000801709ca1bdc2048857160a21542628fbf112a0294748843b00ee031a052c7cb04061bd2050ca6f03e63a9204ec0011d1e07cc787409b8be217cc76485f31d9602742f785f3002e3b540938569098a3b5c03b87d11d9d005e00b809b013b17cc766409b802e026c2f98ed30bde17cc0948ed4813717cc00b803f8be23b2200bc0171e42005c2f88f0b000217c42f785f3007e3a64204800103e6080c7c086cf00fe13947a98e371526119416d81bf1a7d00fe00084091e6a15a4251860f007e080c74c403f90ae215444a8fa71f7e139420480010d9e178474882db0f96074c1f58609055a08a42218675054e19047a540178bde005c265803f0406026c204839d11aa061415682b705b60a9c77f409b840617c42f78f0d099600042f885ef0be60fdc10684050316077468e403f899600042f885ef0042026c75683f71a222bac588907b1aaa38ec01f8ea4813700042f78409159e2ada00bc0010be217bc2f9809b0eca02740c8841d1d22080c00b8f2308121b5c58086e70dd205c4296833102390276005840900023d9475786d70222080c3058e27118a22c409582ad10a2070204dc00100b2026c7538f591eb6080c36286170f1220a45f284050f920774711409b80020164204809b000222c42ab8617144a144c7bb409b90ba10244288b61128d02664598608812713b47cc84eb0ca6076a046c0771dc9022e0bc83fe810f003c7e380fb03060d7a019c87b006609947db800b102500ce0ca82cb0066135c08a883f01f5021616584ab021501f6101878b122501e615f83de80d3152c03440758e6201dc11d81bb0c7e133c3308483088901ce262846d0d5d01be1aa82fd055501a62a78e4c80cf0f7c176833c80c33c6430a8f3080ab060483d813e80570914708401f8a2e07e2000c52f000100460048ef28003007c00080091de6007c015801100aa037c58885351f323bd46da84090f79015602a802b003e3c046ad8e4906b63bd202ac01f000200247798011058a007c77a802b01be36d42ab8fb101ae0302021c1350bae04c200fc011003e010c0008b11001200ac53780130b8623f43c48e0f063a0f74037806103fa25e2024c5a504fe061c3904043803e00040158043009217540fc8a19016e1a1411d85ef03fa429c10d867517da339c60e404380f20b5c08a80430d0a2502024c0490022000400f8b11002623f405281991af501260088001003e2c4418e806f03fa012200fc001001200ac00f8a6f1aba05fc781401f803e0044015801300aa0c74162804100ce00ac0098557014a23f47d88e1d1a8a07fc6f840558056007c009813f00aa019e115849702d9015600f80130aae029447e8fb11af624fc6a2401f8002004c7d58011005601541628061003e086c172831d0026050c2c989c2803f00ac00082c5003e018612e90750a0616bc61f40558022000418e802b0026015412c807503fa01240fc8a19081217bc068821a8093020416d82e516d6140c0a5404389ae2ac2008c049002200ac06f40118092004400080090056004c808907b02ee29bc0fc85ef0086086c0728a1880930044009907b20220272021cb7d022a010c0398239218d007e00985c3104e1e240168bbf04910046008801f005639246da804901be00b2008c1e900020cac00f80090056004472587931b6e3c2c68e804904e61054104869d0e8e22cc2284011805607a4000832b003e01840338069009225ec008406999ee150c6e087ef0cbd00460158001003e07a4195806100ce00442f781f880cf342472a83330fde17bc72b4061803e0184333802c802300ac78d80110435018601680c51c99007e291802b000204e4034813f0012007c537864902ee102403082ee803f0024033807d003d01a600080091e0609546dc4067813e36dc6ae8c911e1e347422580b50dd61a642e185570a7e151c23487a510a201a403390f106de104c0ba401f99ee007c677407d8816262c2ab846d10a243c46a140758026045406c804280e7004c16b816b008501160398ba88047004c16682af03c9005e7828f21008a384a000c0130002005c0118f1100022df403a823b1e3a1124015808d1e49008e015800116fa01d411d85d505ae155c0118ef51e023be42a5878f0f6601f47244023805600045be8075047617542cd8fdf04da0a2c16b801303d223f401180850672089406d812b1c2a1f44707408584fe03e42628fe71289008e2cd8fdf0aae00ac00980a50046347c095827f01f2393426281ac80f7))) (q (q (ReplayFast.packedGroup 6 0x3b2c001804b1aae112c033802304520164014801504161054872884b1132182433a88851da62f2453c40238096000c01480150046019c0288d5708961b0a028c059005210541058a5116ee1fc4262808d113201dc7708ee520ea2f247734023803a0054014804b0302058a00ac01500023a4400a8029000601cc10480010096016401e8d5300a2112c20a85ef21ca3a6c2ed884b025e3a6200ac003009600740c08029002a3a0c0118013026e0b5c03a8e3d1aae3b4c225841508be094c06a8ec880eb000c765407380d60004033404b80e6000c03a806700963b2400480891d99012e001807300ea012c74180670052003c02c840b01123b344c79011020e3b4c6d487f908da24c424888b108c101d6039804b00ea40440104075807a00a430b801d03e6080472c832f009a1b6a039c04b00063b2c74881f303f23c6c03985f114d901ce0018ecb03e63c6c0148201003a393420580731e22162c78b80751dea1b3c00f407580e63c440018ecb01860b2c03a8f1880e7000c76581f3005201cc09d8ef480df0284764404b80060004765800100060164342823b16fa003c81a80b7003a3b4c71e804d005200040528059002a10545d38253079619fc766831f0012110c22f8ec88007007402c80290096024c11d85f316fa000c037861512a628fc797841504a501be02580930be6000c7888adb00dd000e02c804b012617cc0fc80b703fa08ec0048ffd0ec20104278875f08ae190433a809500063c0a04ac61512f63c22049d0110069012e00e85f3038e0604025844b0c2a00a422f80718bf23c22025c01d0be60604025806f812600a40dc84e50bee0182025c01d1c9a071c788800900963c0a017cffd0155007600e806f052e026c038802f00ce07e400b8073805208040048a6f08160254262907504360b942bc80730bc10256014800914de102c1009047135e01ce15b84df1f6e2862017c029003a01bc14b809b00ca3b2c05280991b5202540178ecd1d9201cc615409b804a0c2c02e409980de01942f98ecb012a03b4766409580ca022602c809f124101c60358e9100ca40b2037c06f03f2029c4df88eb06b201c40f980a480e30074010907b00a603ac05c406f803a0144038806f00d501c600e805100de17c400e805114de005c00e80710146019a03ac4e50052143c451407182f600d2037c639002d014606f8e8d03e64372013c5f303f100760098007004e001400080531b52014400e81e3045201ba00ec05900e2009c0148015044a0a4c002813700a240fc32084430002010400e85f50bde117c554401d80b201c40138029002a08941498005026e014481f86410002019c31f873308ba12943a9815f079607f416b852f061e007400b85f117ba30ac26f84c506ed007602880530bf6002420184dd003a044c3004027800a01c402c802700ea0c1c06540038052103c001809880eb009c002807100b201d408c81a1019501d6091802703fa014402985f3003b00a40e38527016a00743cc8220804f0014038805903ca078c2fb80c105da17cc2fc81fb004e0ebc1d083ad03f203a438d8121185605642b182350a1101c60388ffc80df3b2c0378d5680e3001411182cd025a03cc0a9811880df00a4225844e80cf0dd4765405980e217cc02c809b00b23b2a00dc40b0036117a02cc5d5000207cc0ea4039827a005a01bc299155500a60148067000207cc74880370052019c00081f30c2a272201bc02900ce00040f9829900ea343c2f781f307e2000420480211d1a075474d807f1bfa01bc00585db05e604ac74c80cd025200dc01c805903fa0a2c0ae87c10c7204f45e4808911621d746a9407f83e6000474d81d5012a176c74c40758052019c032c1f300020194748406780520004033800903f205dc0358a6f0146037c0c48409000201ac101807f04561ff417282ad0d120612033c01703f100a603a802900ce034406380d3801a084c41640c78c2e18545448025006a2c4425885f90c2a18e408f85f31e12012c0e340c184460c1c17640678182031c06880ab0bf2185410990d51f1643ac2f985f7016e09b40fd80671e1201845238f2f04c2149c32d846d0e922922068c61510b1032e10782ed157d031e060861510b202ac00585f905b6185410981e503c643ac2f985f704da0ab411982ed03f23c240308f2f0b320c1c5ca8a490e3a13b434a86cb136100a603a8029018317cc038402980ea17dc68f8029012717e478140298be607e478c8093208a00a401280350c722c44726804b1abd00a601482ed1f15024e78a80a70156084c00681e5055a024c7088f8b0466084c05b800d21d6030441e409385ce024c2c140c18426003412c812b060e051a046c4c50996023203ac0a5002e3b2c3088ecf06ea02940048ec9081203046d4874f0f7a21547d3889521e2355c03a82bd004101d603a80b70bde3b4c0fe8bc91da9030668b8b11015b3b2c07080091d92091c6ab40a59da21854765409f898a132c03b8ed28123014c056408b804a3a0a040c065007a000474e859b1fbe024474983b3194613142738dfd000202042a9817f1c72022c6a94091800200f4040802d009a08bc1ee813c81030004687840b0cd101960f98001007a019463683f1013e0a6432380210122029474d82e51f9e0ca404085351f1e09c47c440a580ca07cc00080fc80cb) (ReplayFast.packedGroup 6 0x1c468e40298ba217f2002c005013a0024014800d008a17dc10989b3016e01c4021880501d200ba022c00500520004022853b1d96009c0278fb11b52027c10e404f800200240c98ec8808b130426280050002002402a8ec88077231c7244029805204340674029800a00ec0148027017e03dc6774029801200a47d38d5d08960a1a01dc09d173a199c00a4005813a12c4002896d03e20052002c00503e6027406c813c800b17dc02e9045006a17cc03c83d3007600140fe824303ee108c10b8293055a0b2c15586410c7e110c1be84c1098a0114004880d05323ab43558eaa808b002440682991a2100ee0cd828d019219042c480ee800b027402e9045006a01e412d8b4b01fe07ec1ec83d30be600242dc8005009e01fc01d80af08ce037435b85ab0902128436385df0a76190425f8229098a01141568081013602cc68f409b801202cc3578636810333bc004841503661abc6aa407f8012057420c85d1093e0d3203cc5f300ba411414182fb0eae01e2033c01b0a0603c483a4055881202d2016c02d000d00be26084bf0abe144200dc01500820a5c017801a809b096c13083de80930064068401b803600247648f0300aa0024032804d052e026c29187928037006c02480bf01ae345a024c0df003702fc02682970102019400d80491a5603e45888dc48093000407585230175006e02680490216006c7db80cb09be0dc46b2404985c60a5c04080631e2e019479b800101d601ac03a802700fe02ec19f870501ee0ab40248d66809b38440e6804d00ce00340038041114a036c2f98e1680cf0734682840b00ce0054214803681b70394026c29701560414258804b0056013407d40779ffe01ca038c21301d9016618e84d7022a05641ff401b80b2006a02ac0090196357200dc107021e0414085801b022a14ec06d8523058a002c02a867b00ee3fcc038844b001235742368d4281b7045429d801b0a46042c06d801f19dd036e00d8fb709be148c26b810b00120dfc06d410f820e0164055410d817e347a085c00900323c0a00dc01b020f135c16b826d0bde1a9c19d84548037006c08384b112da03140de401b820e00d4258896d00123c0c1c0801a820f17cc258896d01b2002403081070a363c0a083c099017e06040268b111a3d04160048e8301023a3a081c0991d9d03fe2ff81b081fb080c073400380c21fe400140fb8a4625b207cc1f303263c6a01cc1550072390a07bc047092d010e005804281e700047654033832a21ec1cb8025012600ca076c0090b9d03ae1a4809a81cf3fb4014408180023a440408e8c81cb000470340bb807202ea05ec24b017a130204ec09d01ca038204ec1f3013a01940008e8c81cb005404e80ab0a462bb409f40e18a46037e070801481b714546ae409d86b2148c8158639013a07cc6a987c5089a3a4204ec0df0c720d64815802514ea3b4c765809d0a4623ac84382ad0896356406d871d01ca2f1a06dc7190e2a036c31e83ab051e1092072c8a900e9037e31c83592056009453a80de813b18e41ac902b004a29d4221809d01bf3b4c01288eb055a0d6406f853b0e321c74072409d83e61f1404e40e59d9a132c8288bc681bf00947f88ecc81b7190c31f84a721750366030851b1d95035e5888ecb032636a2050c05701c23b2c22580d706e6028402f8ed70a9a345c71e8a7501b5035e76980d589960272068c0091d9101f62b081a72109000e001807c819b000c0bf405f8006017a065c003049d031e001814c8187000c22d40c180060e4205fc003056902e60018912816b000c1d240b380060512053c0030add029600189088147000c4a440a180061b4a04fc0031611027600181c48137000c461409980060f0a04bc00307e90256001877e811b000c3804089800618c2042c0030e2d01fe001832880ef000c37940758006166a039c0030ae901c6001843e80df000c385406b80060c32033c0031315018e001897e80c3000c2e14059810a00ca028c0030f09012e0018876807f000c2a9403d80061b8a01bc003092900b602080148053000c2c740278006155a011c52f0069007e001839a803b00246db8019800606d200ac02d0007006400a80030c2a01c42f98019802a007401f80a4802b0054001c003003a14bc7658019004a00242f980368033000c00f8029039e006401280090c7240440c0827b1e05007e00e802700cd000e00f85f9003e000c014804b004617cc78180a700c2103c4308e1080470ab40118059007a1a140c0804b003e000c01485f31e06018412881b8809717dc00f4023803e008c020802e804700a401181f914de102c025809709da0622025c0031c2100f6055801e8047008c00180291e063c4420587371c21008e5ee8c2b09be2694781401f9d96007601e86170096008c014801d040219e40f9801e807b00740f98f1b007a012c011801d03e600a406f840b085e04ec39b8a20809700740f9804b03d611ea025c04b0a560072025c00103d2185c03786130c2e267a011c01d03e6000c115401d8002008c01e804b006e00740358e8d1d1e17bc03f404b8012008c000805900d602fc749402380023a4200ec001000637f200ac91d0029006e04e8ec8802b006c0144003800600540fc80a503e600040ce8e90802b008c00a804b00a207cc1778029040200740c084150f22018c05940518006)) (q (ReplayFast.packedGroup 5 0x40446dd400b8012001c0068ecb01e63a440f98073004e3c6c3e9887f00d212ec25c8095098a3c5c43d82cb032a028c1cf833f1a3e021c0058181029d0036004803f000d002600180050012003407a8e4e801b00140048003004a00cc2b98865058e26cc006823f1e61003600884cb001900467978e5502023862006c05101863412004c003004a3c44019857310ca3c5c78c803d1c21001e71e80010175001600b8003800a001c0048003039e023405d4005802a148c002813e8013001400e4007800a0084000800380060122002c009202200340008005000e354c0088e8e800f003400c90110132009c020831d036e001a00cc009202235740448005a02200146b180031e26011c081400d8006404405640038be6000a003c0051a4600446774003800e00640048ef3001a006c76480010006008200dc00d0032002400380231de5003600c8009000a3c1c0068d5d162234745ce80c71d1d003600c8009000a3c1c377805708a6003476480011d1e1d141018096801b002400c80051e0e114c78480071de6265402f8e8f01a63472003c019000a002414b8029003617dc02e8027173a21447d88f071aba114c143800d000e01040a48f02803700640048ec900ca00a400c801b00020a5c0048f0d008a3a3a00dc01b052e0024281825d20ea019c2c0879300d60b6c09081ab0ad500a600c8029003a00140048f0708563c0a014c01900123c22008c4530109001600c801100520a9c15680050002002407e8e8e8053001400080091d1e0b6c05c4005802214bc0688093002203442fb80cf005200c4154833f005e020c2f9800500123c3c78681af1e1100c600882c301a200440198029002217dc00280bd006240fc017803501c608f412d83cb051e2d2c07f863d015e0e5406e40318be6001405e909d214e190c340858908b900a60088005008600bc01483d907a20bc413c823d0be60a9c05e909c805300443128011005e00d40bd8053008617dc00483df009a00a41548031016202a406e828d0ac217cc13a8480806317fc8458108805300440178035009e05ec02985f7054605a403e855b0be600a4048828d052a03bc3204029800a002485284810052127401884be809f05ec02985f705560854415829103a2024484580dc80870d4c821402f8a5e00460048019005e00440008ec880230064017801100123b240218e8e808b01d4411801b00120b944538063014a1e4c78580591a39010e00d80090406039c15682b71e16135c06090750d4e34743ba8454805f02ac00c800500123c3c779802f1c9601d441187e5055a1a141bd402f80120064779801b0a463574781844b00be) (q (ReplayFast.packedGroup 4 0x16001800b000a073c012800703e6002400680111ab635ac6af804b07b60a0403a80a51fbe0b6c1718ca30c5200aa008c003039e0094003800d0402012c02d8026801b000c005800d000a073c012800703e633bc68f807b1a550036439804a8017000c0028d61019a3c42002c0110006073c012800703e6002c03a8fdf00c2209c3ec800d0a46003c05d808d002a2c446e28db5000a05446bd401580c21fe40138931014e347a008c009001500360058009039e012c29180bb011e00ea005c00300c2002c6908b110a461d62005c00300c21e243fc8ca100ae073c012800700da02945a4821103be0da4137831707261e1c40780c7045900260018001039e009400380270016148c6af87b91b72028c3b34007839e3b2c070803f007100160628a0480030004002852314ea001c0668d6a800f001c2a58001032a0cfc03b806f0e3a0b2c55083b3000d00060068007000a148c00089231d32359c0f9844b0011003600380050006148c29780251aae112c05080851d91002641c80d51e6d001e00180051e22148c6b0844b000e3b3401282c71366017c690400780063c440028003000e005c78f40078006148c6b0844b13a600dc6dd82c5082a3482002c003000a0024003800b1e223b3478f80011d2601cc0f98ff31e4a06340ff84731ac2) (ReplayFast.packedGroup 1 0x2d000a004c0078d530006001404580071d22000400f8e8d0a96019474e40078006001474980130059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32800 : (runProg 6 (evenMask 217) (s32800,get4 s32800 0) p32800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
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
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h52 h57 h67 h73 h74 h85 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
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
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32800 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z992,Z5061,Z992,Z992⟩,⟨(R u115 Z1797 115),Z5996,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u52 Z2647 52),Z7316,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z292,Z3706,Z292,Z292⟩,⟨(R u32 Z1221 32),Z5217,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u101 101),Z6444,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2882,Z7488,Z2882,Z2882⟩⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,⟨Z1400,Z5379,Z1400,Z1400⟩,⟨Z2230,Z6745,Z2230,Z2230⟩,⟨Z3120,(R (R Z7642 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z706,Z4757,Z706,Z706⟩,⟨(R u96 Z1558 96),Z5712,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),(R Z7060 u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3324,Z7852,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3557,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1038 u116 116),Z5097,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1869 u116 116),Z6092,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2743,Z7349,Z2743,Z2743⟩⟩,⟨⟨(R Z323 u3 3),Z3765,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5259,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2064 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,Z7518,Z2991,Z2991⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4117,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5508,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3165,(R (R Z7670 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z762,Z4818,Z762,Z762⟩,⟨(R u96 Z1600 96),Z5759,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),Z7091,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3375⟩⟩,⟨⟨⟨Z194,Z3617,Z194,Z194⟩,⟨(R Z1145 u85 85),Z5139,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1897 u33 33),Z6238,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7416,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z377,Z3825,Z377,Z377⟩,⟨Z1337,Z5286,Z1337,Z1337⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6491 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3031,Z7559,Z3031,Z3031⟩⟩,⟨⟨Z628,Z4405,Z628,Z628⟩,⟨Z1472,Z5565,Z1472,Z1472⟩,⟨Z2304,Z6883,Z2304,Z2304⟩,⟨Z3222,(R Z7710 u101 101),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4904,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5830,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3430⟩⟩,⟨⟨⟨Z262,Z3661,Z262,Z262⟩,⟨Z1191,Z5172,Z1191,Z1191⟩,⟨(R Z1974 u101 101),(R (R Z6304 u21 21) u85 85),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u115 Z2818 115),Z7454,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R u74 Z497 74),Z3858,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1371,Z5306,Z1371,Z1371⟩,⟨Z2200,Z6650,Z2200,Z2200⟩,⟨Z3075,(R Z7605 u101 101),Z3075,Z3075⟩⟩,⟨⟨Z660,Z4649,Z660,Z660⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R (R Z6975 u21 21) u85 85),Z2334,Z2334⟩,⟨Z3264,Z7792,Z3264,Z3264⟩⟩,⟨⟨(R Z930 u81 81),Z4957,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1656 96),Z5870,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),(R Z7149 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3509,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 Z999 52),Z5065,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 (R u34 Z1821 34) 52),Z6022,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z7324 u101 101),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z296,Z3719,Z296,Z296⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,(R (R Z6451 u21 21) u85 85),Z2028,Z2028⟩,⟨(R Z2891 u116 116),Z7497,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3884,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1405,Z5394,Z1405,Z1405⟩,⟨Z2236,(R (R Z6781 u21 21) u85 85),Z2236,Z2236⟩,⟨(R Z3127 u57 57),(R (R Z7656 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z735,Z4773,Z735,Z735⟩,⟨Z1572,Z5731,Z1572,Z1572⟩,⟨(R u112 Z2385 112),Z7066,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3328⟩⟩,⟨⟨⟨Z181,Z3564,Z181,Z181⟩,⟨Z1095,Z5107,Z1095,Z1095⟩,⟨Z1875,Z6118,Z1875,Z1875⟩,⟨Z2750,(R Z7373 u101 101),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z3773,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5263,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2071 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7535,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z591 u10 10),Z4205,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1432 32),Z5537,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R (R Z7679 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z767,Z4843,Z767,Z767⟩,⟨(R u96 Z1604 96),Z5765,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3632,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1155,Z5143,Z1155,Z1155⟩,⟨(R u34 Z1930 34),(R (R Z6246 u21 21) u85 85),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2789,(R (R Z7423 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z382,Z3830,Z382,Z382⟩,⟨Z1342,Z5290,Z1342,Z1342⟩,⟨(R u34 Z2141 34),Z6516,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3035,(R (R Z7569 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z638,Z4457,Z638,Z638⟩,⟨Z1485,Z5583,Z1485,Z1485⟩,⟨Z2311,Z6931,Z2311,Z2311⟩,⟨Z3233,Z7723,Z3233,Z3233⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4919,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1644 96),Z5836,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R Z7120 u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3436⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3670,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1198 u85 85),Z5181,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1981,(R (R Z6353 u21 21) u85 85),Z1981,Z1981⟩,⟨Z2823,Z7459,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z501 74),Z3864,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1377,Z5332,Z1377,Z1377⟩,⟨Z2205,Z6686,Z2205,Z2205⟩,⟨(R Z3100 u116 116),(R Z7611 u101 101),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z667 u73 73),Z4709,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1530 32),Z5685,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2343 u101 101),(R (R Z6980 u21 21) u85 85),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7810 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z936,Z4996,Z936,Z936⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R Z5907 u21 21) u85 85),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2487 112),Z7165,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3533,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z5069,Z1017,Z1017⟩,⟨(R u52 (R u34 Z1830 34) 52),Z6040,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨(R u49 Z2687 49),(R (R (R Z7335 u21 21) u85 85) u101 101),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R (R Z6459 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,(R (R (R Z7504 u21 21) u85 85) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z544,Z3981,Z544,Z544⟩,⟨Z1409,Z5414,Z1409,Z1409⟩,⟨Z2240,Z6797,Z2240,Z2240⟩,⟨Z3147,(R (R (R Z7660 u21 21) u85 85) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z739,Z4779,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5744,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z7078,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3337⟩⟩,⟨⟨⟨Z185,Z3575,Z185,Z185⟩,⟨Z1133,Z5116,Z1133,Z1133⟩,⟨Z1885,(R (R Z6124 u21 21) u85 85),Z1885,Z1885⟩,⟨(R Z2757 u50 50),Z7392,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3799,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1311,Z5267,Z1311,Z1311⟩,⟨Z2083,(R (R Z6481 u21 21) u85 85),Z2083,Z2083⟩,⟨Z3006,(R Z7542 u101 101),Z3006,Z3006⟩⟩,⟨⟨Z600,Z4241,Z600,Z600⟩,⟨(R u96 Z1446 96),Z5547,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z6849,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R (R Z7683 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z773,Z4860,Z773,Z773⟩,⟨(R u96 Z1608 96),Z5787,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z7102,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3639,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨(R u34 Z1942 34),Z6274,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2797,(R (R Z7429 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z391,Z3847,Z391,Z391⟩,⟨(R u74 Z1349 74),Z5296,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2166 74),(R Z6572 u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u115 Z3045 115),(R (R Z7574 u21 21) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R Z644 u9 9),Z4509,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1502,Z5624,Z1502,Z1502⟩,⟨Z2315,Z6945,Z2315,Z2315⟩,⟨Z3248,Z7729,Z3248,Z3248⟩⟩,⟨⟨Z894,Z4924,Z894,Z894⟩,⟨(R u96 Z1648 96),Z5857,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),Z7125,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3443⟩⟩,⟨⟨⟨Z277,Z3679,Z277,Z277⟩,⟨(R u32 Z1206 32),Z5185,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1992,(R (R Z6401 u21 21) u85 85),Z1992,Z1992⟩,⟨Z2833,Z7470,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z505 74),Z3870,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1388,Z5357,Z1388,Z1388⟩,⟨Z2212,Z6729,Z2212,Z2212⟩,⟨Z3105,Z7628,Z3105,Z3105⟩⟩,⟨⟨Z679,Z4734,Z679,Z679⟩,⟨(R u32 Z1534 32),Z5695,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6990,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7827,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5015,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z7295 u21 21) u85 85),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨Z159,Z3540,Z159,Z159⟩,⟨Z1027,Z5077,Z1027,Z1027⟩,⟨(R (R Z1865 u98 98) u116 116),Z6058,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R Z2705 u21 21),(R (R Z7340 u21 21) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩⟩,⟨⟨Z310,Z3761,Z310,Z310⟩,⟨Z1255,Z5252,Z1255,Z1255⟩,⟨(R u48 Z2048 48),(R (R (R Z6463 u21 21) u85 85) u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7509 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4017,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1418 32),Z5459,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R Z6810 u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7665 u21 21) u85 85) u101 101),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z746,Z4799,Z746,Z746⟩,⟨(R u32 Z1580 32),Z5752,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z7084,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3352⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3613,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1139,Z5132,Z1139,Z1139⟩,⟨(R Z1892 u33 33),Z6160,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2776,(R (R Z7399 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨(R Z1331 u10 10),Z5275,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6486 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7548,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4301,Z618,Z618⟩,⟨(R u96 Z1456 96),Z5561,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R Z6858 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R (R Z7687 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4880,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1631 32),Z5813,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7110 u21 21) u85 85) u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3424⟩⟩,⟨⟨⟨Z250,Z3645,Z250,Z250⟩,⟨(R Z1172 u21 21),Z5164,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1970,Z6290,Z1970,Z1970⟩,⟨Z2807,(R (R Z7433 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,⟨Z1355,Z5302,Z1355,Z1355⟩,⟨(R u74 Z2178 74),(R Z6610 u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u52 Z3060 52),Z7581,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z653,Z4585,Z653,Z653⟩,⟨Z1511,Z5666,Z1511,Z1511⟩,⟨Z2327,Z6964,Z2327,Z2327⟩,⟨Z3252,Z7780,Z3252,Z3252⟩⟩,⟨⟨Z920,Z4930,Z920,Z920⟩,⟨(R u96 Z1652 96),Z5863,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),Z7142,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3449⟩⟩,⟨⟨⟨Z284,Z3699,Z284,Z284⟩,⟨(R u32 Z1215 32),Z5197,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2002,(R Z6418 u101 101),Z2002,Z2002⟩,⟨(R u52 Z2847 52),Z7484,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3875,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1396,Z5362,Z1396,Z1396⟩,⟨Z2225,Z6737,Z2225,Z2225⟩,⟨Z3113,(R (R Z7638 u21 21) u85 85),Z3113,Z3113⟩⟩,⟨⟨(R u74 Z702 74),Z4744,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1548 96),Z5703,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z7055,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7844,Z3320,Z3320⟩⟩,⟨⟨(R u115 Z980 115),Z5057,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z5982 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z7305,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3505,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u52 Z993 52),Z5062,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5998 u101 101),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u52 Z2648 52),Z7317,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5224,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u101 101),Z6446,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2887 u116 116),(R (R Z7489 u21 21) u85 85),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,⟨Z1401,Z5381,Z1401,Z1401⟩,⟨Z2231,Z6746,Z2231,Z2231⟩,⟨Z3121,(R (R (R Z7652 u21 21) u85 85) u101 101),Z3121,Z3121⟩⟩,⟨⟨(R u74 Z714 74),Z4760,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1559 96),Z5720,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z7063,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3325⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3559,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1039 u116 116),Z5100,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6094,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2744,Z7363,Z2744,Z2744⟩⟩,⟨⟨(R Z326 u3 3),Z3767,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1281,Z5260,Z1281,Z1281⟩,⟨(R u112 Z2065 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7520,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z565,Z4121,Z565,Z565⟩,⟨(R u32 Z1426 32),Z5524,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3167,(R (R Z7671 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z763,Z4821,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5760,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z7092,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3618,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1147,Z5140,Z1147,Z1147⟩,⟨Z1924,Z6240,Z1924,Z1924⟩,⟨(R (R Z2785 u114 114) u117 117),Z7419,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z3826,Z378,Z378⟩,⟨(R u74 Z1339 74),Z5287,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6492 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3032,Z7562,Z3032,Z3032⟩⟩,⟨⟨Z632,Z4409,Z632,Z632⟩,⟨Z1476,Z5571,Z1476,Z1476⟩,⟨Z2305,(R (R Z6889 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3226,(R Z7711 u101 101),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4910,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5831,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3432⟩⟩,⟨⟨⟨Z263,Z3663,Z263,Z263⟩,⟨Z1193,Z5173,Z1193,Z1193⟩,⟨(R (R Z1975 u98 98) u101 101),(R Z6318 u101 101),(R (R Z1975 u98 98) u101 101),(R (R Z1975 u98 98) u101 101)⟩,⟨(R u115 Z2819 115),Z7456,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R u74 Z498 74),Z3859,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1374,Z5309,Z1374,Z1374⟩,⟨Z2202,Z6676,Z2202,Z2202⟩,⟨Z3081,(R Z7608 u101 101),Z3081,Z3081⟩⟩,⟨⟨Z664,Z4681,Z664,Z664⟩,⟨(R u32 Z1521 32),Z5679,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2337,(R (R Z6977 u21 21) u85 85),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7794,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4960,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5871,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),(R Z7150 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3510,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u52 Z1005 52),Z5066,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u34 Z1822 34),Z6026,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7328,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z297,Z3724,Z297,Z297⟩,⟨(R u96 Z1238 96),Z5231,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u101 101),(R (R Z6452 u21 21) u85 85),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2892 u116 116),Z7499,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z535 u9 9),Z3885,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1406,Z5402,Z1406,Z1406⟩,⟨Z2237,Z6789,Z2237,Z2237⟩,⟨(R Z3130 u57 57),(R (R Z7657 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z736,Z4774,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5733,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2386 112),Z7067,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3331⟩⟩,⟨⟨⟨Z182,Z3566,Z182,Z182⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨Z2754,(R Z7376 u101 101),Z2754,Z2754⟩⟩,⟨⟨(R Z348 u67 67),Z3774,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5264,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2073 112),(R (R Z6477 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),Z7536,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z593 74),Z4213,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1440 96),Z5540,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R (R Z7680 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z768,Z4848,Z768,Z768⟩,⟨(R u96 Z1605 96),Z5767,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z7096,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3633,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1158,Z5144,Z1158,Z1158⟩,⟨(R u34 Z1931 34),(R (R Z6248 u21 21) u85 85),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2790,(R (R Z7425 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z383,Z3831,Z383,Z383⟩,⟨(R u74 Z1343 74),Z5291,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u34 Z2144 34),Z6526,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u115 Z3042 115),(R (R (R Z7570 u21 21) u85 85) u101 101),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z640 u9 9),Z4473,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1490 u21 21),Z5586,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2312,Z6933,Z2312,Z2312⟩,⟨Z3234,Z7724,Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4921,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1645 96),Z5837,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z7121,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3672,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1199,Z5182,Z1199,Z1199⟩,⟨Z1989,(R (R Z6354 u21 21) u85 85),Z1989,Z1989⟩,⟨(R u115 Z2830 115),Z7460,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u74 Z502 74),Z3866,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1380,Z5336,Z1380,Z1380⟩,⟨Z2208,Z6698,Z2208,Z2208⟩,⟨Z3101,Z7614,Z3101,Z3101⟩⟩,⟨⟨(R Z669 u73 73),Z4717,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1531 32),Z5686,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2345 u101 101),(R (R Z6981 u21 21) u85 85),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7813 u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z941,Z5001,Z941,Z941⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5951,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2501 49),Z7167,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3534,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z5070,Z1018,Z1018⟩,⟨(R u34 Z1833 34),(R (R Z6053 u21 21) u85 85),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2692 49),(R (R Z7336 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z304,Z3758,Z304,Z304⟩,⟨(R u96 Z1245 96),Z5247,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,(R (R Z7505 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z545,Z3985,Z545,Z545⟩,⟨Z1411,Z5417,Z1411,Z1411⟩,⟨Z2241,(R Z6798 u101 101),Z2241,Z2241⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z7662 u21 21) u85 85) u101 101),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z740,Z4782,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5745,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),Z7081,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3339⟩⟩,⟨⟨⟨Z186,Z3589,Z186,Z186⟩,⟨Z1134,Z5122,Z1134,Z1134⟩,⟨Z1886,Z6126,Z1886,Z1886⟩,⟨(R Z2759 u50 50),Z7393,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨Z1312,Z5269,Z1312,Z1312⟩,⟨Z2084,(R (R Z6483 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3009,(R Z7544 u101 101),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z605 74),Z4249,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1450 96),Z5548,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6852,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3192,(R (R Z7684 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z774,Z4868,Z774,Z774⟩,⟨(R u32 Z1627 32),Z5788,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),Z7104,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3641,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1168,Z5151,Z1168,Z1168⟩,⟨(R u34 Z1943 34),Z6278,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2801,(R (R Z7430 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z392,Z3848,Z392,Z392⟩,⟨(R u74 Z1350 74),Z5298,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2168,Z6586,Z2168,Z2168⟩,⟨(R Z3048 u121 121),(R (R Z7575 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z646,Z4557,Z646,Z646⟩,⟨Z1504,Z5649,Z1504,Z1504⟩,⟨Z2316,(R (R Z6947 u21 21) u85 85),Z2316,Z2316⟩,⟨Z3249,Z7731,Z3249,Z3249⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4926,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5859,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z7126,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3445⟩⟩,⟨⟨⟨Z281,Z3680,Z281,Z281⟩,⟨(R u32 Z1209 32),Z5186,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,(R (R Z6402 u21 21) u85 85),Z1993,Z1993⟩,⟨(R Z2837 u117 117),Z7479,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3871,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1389,Z5359,Z1389,Z1389⟩,⟨Z2214,Z6730,Z2214,Z2214⟩,⟨Z3107,(R (R Z7634 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z680,Z4738,Z680,Z680⟩,⟨(R u32 Z1535 32),Z5696,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R Z7012 u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,Z7828,Z3317,Z3317⟩⟩,⟨⟨Z967,Z5028,Z967,Z967⟩,⟨Z1770,Z5959,Z1770,Z1770⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7296,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨Z161,Z3542,Z161,Z161⟩,⟨Z1029,Z5082,Z1029,Z1029⟩,⟨(R Z1866 u98 98),Z6084,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2734,(R (R Z7341 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨(R Z1275 u9 9),Z5253,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2050 48),(R (R (R Z6464 u21 21) u85 85) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R (R Z7510 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4033,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1419 32),Z5464,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R (R Z6818 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R (R Z7666 u21 21) u85 85) u101 101),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z747,Z4805,Z747,Z747⟩,⟨(R u32 Z1581 32),Z5753,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R Z7087 u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3357⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3614,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨(R Z1893 u33 33),Z6162,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2780,Z7402,Z2780,Z2780⟩⟩,⟨⟨Z360,Z3817,Z360,Z360⟩,⟨(R Z1333 u10 10),Z5277,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6488 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7550,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4381,Z621,Z621⟩,⟨(R u96 Z1457 96),Z5562,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z6859 u101 101),Z2295,Z2295⟩,⟨Z3208,Z7702,Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4881,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5815,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3425⟩⟩,⟨⟨⟨Z251,Z3647,Z251,Z251⟩,⟨Z1180,Z5166,Z1180,Z1180⟩,⟨(R (R Z1971 u98 98) u101 101),(R (R Z6301 u21 21) u85 85),(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩,⟨(R Z2808 u51 51),Z7435,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z404,Z3855,Z404,Z404⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R u74 Z2181 74),(R Z6616 u101 101),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u52 Z3061 52),Z7584,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨Z654,Z4633,Z654,Z654⟩,⟨(R Z1513 u85 85),Z5668,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2328,(R (R Z6971 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3260,Z7781,Z3260,Z3260⟩⟩,⟨⟨Z921,Z4932,Z921,Z921⟩,⟨(R u96 Z1653 96),Z5865,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),Z7143,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3451⟩⟩,⟨⟨⟨Z287,Z3701,Z287,Z287⟩,⟨(R u32 Z1216 32),Z5203,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6422,Z2010,Z2010⟩,⟨Z2864,Z7485,Z2864,Z2864⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3876,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1397,Z5368,Z1397,Z1397⟩,⟨Z2226,Z6739,Z2226,Z2226⟩,⟨Z3114,(R (R Z7639 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨(R u74 Z703 74),Z4746,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1549 96),Z5704,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,Z7849,Z3321,Z3321⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5058,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z5983 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R u115 Z2626 115) u116 116),Z7306,(R (R u115 Z2626 115) u116 116),(R (R u115 Z2626 115) u116 116)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 Z996 52),Z5063,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1818,Z6012,Z1818,Z1818⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7318,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z294,Z3710,Z294,Z294⟩,⟨(R u96 Z1232 96),Z5225,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u101 101),(R (R Z6449 u21 21) u85 85),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2888 u116 116),(R Z7493 u101 101),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨Z531,Z3882,Z531,Z531⟩,⟨Z1402,Z5389,Z1402,Z1402⟩,⟨Z2233,(R (R Z6767 u21 21) u85 85),Z2233,Z2233⟩,⟨Z3125,(R (R Z7653 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨Z721,Z4763,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5727,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z7064,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3326⟩⟩,⟨⟨⟨Z178,Z3560,Z178,Z178⟩,⟨(R Z1040 u116 116),Z5104,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1873,Z6106,Z1873,Z1873⟩,⟨Z2748,Z7366,Z2748,Z2748⟩⟩,⟨⟨Z328,Z3769,Z328,Z328⟩,⟨(R (R Z1302 u81 81) u121 121),Z5261,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7531 u101 101),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z588 u10 10),Z4173,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1430 32),Z5530,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3168,(R (R Z7672 u21 21) u85 85),Z3168,Z3168⟩⟩,⟨⟨Z764,Z4822,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5762,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z7093,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3619,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R u34 Z1925 34),Z6244,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2786 u114 114),Z7421,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z3827,Z379,Z379⟩,⟨Z1340,Z5288,Z1340,Z1340⟩,⟨Z2136,Z6498,Z2136,Z2136⟩,⟨(R u115 Z3033 115),Z7563,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z633,Z4417,Z633,Z633⟩,⟨Z1478,Z5580,Z1478,Z1478⟩,⟨Z2308,(R (R Z6920 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3228,Z7714,Z3228,Z3228⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4912,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1642 32),Z5832,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3433⟩⟩,⟨⟨⟨Z267,Z3665,Z267,Z267⟩,⟨(R Z1195 u85 85),Z5178,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1976 u98 98),Z6340,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2821,Z7457,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z499 74),Z3861,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1375,Z5312,Z1375,Z1375⟩,⟨Z2203,Z6680,Z2203,Z2203⟩,⟨Z3082,(R Z7609 u101 101),Z3082,Z3082⟩⟩,⟨⟨(R Z665 u73 73),Z4689,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1522 32),Z5681,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,(R (R Z6978 u21 21) u85 85),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7801 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4971,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5872,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),(R Z7151 u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3528,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1010,Z5067,Z1010,Z1010⟩,⟨Z1825,Z6030,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z7332 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,Z3733,Z298,Z298⟩,⟨(R u96 Z1241 96),Z5233,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R (R Z6457 u21 21) u85 85),Z2030,Z2030⟩,⟨Z2946,(R (R Z7501 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3886,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1407,Z5405,Z1407,Z1407⟩,⟨Z2238,Z6792,Z2238,Z2238⟩,⟨(R Z3131 u57 57),(R (R Z7658 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z737,Z4775,Z737,Z737⟩,⟨(R u32 Z1574 32),Z5738,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),Z7069,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3333⟩⟩,⟨⟨⟨Z183,Z3569,Z183,Z183⟩,⟨(R Z1119 u21 21),Z5110,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1880,(R (R Z6121 u21 21) u85 85),Z1880,Z1880⟩,⟨(R Z2755 u50 50),Z7379,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3793,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z7537,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z594 74),Z4221,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1444 96),Z5541,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z6830,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R (R Z7681 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z771,Z4854,Z771,Z771⟩,⟨(R u96 Z1606 96),Z5777,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),(R Z7099 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3635,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1165,Z5145,Z1165,Z1165⟩,⟨Z1934,Z6252,Z1934,Z1934⟩,⟨Z2795,(R (R (R Z7426 u21 21) u85 85) u101 101),Z2795,Z2795⟩⟩,⟨⟨Z385,Z3832,Z385,Z385⟩,⟨(R u74 Z1347 74),Z5292,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2159 u10 10),Z6528,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u115 Z3043 115),(R (R Z7571 u21 21) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z642,Z4497,Z642,Z642⟩,⟨Z1498,Z5597,Z1498,Z1498⟩,⟨Z2313,(R (R Z6934 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3235,Z7727,Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4922,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1646 96),Z5841,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z7123,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3439⟩⟩,⟨⟨⟨Z275,Z3675,Z275,Z275⟩,⟨Z1201,Z5183,Z1201,Z1201⟩,⟨Z1990,(R (R Z6355 u21 21) u85 85),Z1990,Z1990⟩,⟨(R u115 Z2831 115),(R Z7463 u101 101),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u74 Z503 74),Z3868,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1381,Z5337,Z1381,Z1381⟩,⟨Z2209,Z6708,Z2209,Z2209⟩,⟨(R Z3103 u116 116),Z7623,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z670 u73 73),Z4725,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1532 32),Z5691,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z6983,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7815 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5007,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5956,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7169,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨Z141,Z3536,Z141,Z141⟩,⟨Z1021,Z5071,Z1021,Z1021⟩,⟨(R u52 (R u34 Z1834 34) 52),(R (R Z6054 u21 21) u85 85),(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨(R u49 Z2693 49),(R (R Z7338 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z308,Z3759,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5248,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R (R (R Z6461 u21 21) u85 85) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7507 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z3993,Z548,Z548⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R u48 Z2243 48),Z6802,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7663 u21 21) u85 85) u101 101),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z741,Z4789,Z741,Z741⟩,⟨(R u32 Z1578 32),Z5746,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z7082,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3341⟩⟩,⟨⟨⟨Z187,Z3591,Z187,Z187⟩,⟨Z1137,Z5127,Z1137,Z1137⟩,⟨Z1887,Z6134,Z1887,Z1887⟩,⟨Z2774,Z7394,Z2774,Z2774⟩⟩,⟨⟨Z354,Z3806,Z354,Z354⟩,⟨Z1314,Z5271,Z1314,Z1314⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6484 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3018,(R Z7545 u101 101),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z606 74),Z4273,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1451 96),Z5551,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6853,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3201,(R (R Z7685 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z775,Z4875,Z775,Z775⟩,⟨(R u32 Z1628 32),Z5801,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R (R Z7107 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3399⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3642,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R Z1169 u21 21),Z5152,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1948,Z6284,Z1948,Z1948⟩,⟨Z2802,(R (R Z7431 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z398,Z3850,Z398,Z398⟩,⟨(R u74 Z1352 74),Z5299,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),Z6588,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3052,(R (R Z7576 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4573,Z647,Z647⟩,⟨Z1505,Z5657,Z1505,Z1505⟩,⟨Z2318,Z6950,Z2318,Z2318⟩,⟨Z3250,(R Z7772 u101 101),Z3250,Z3250⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4927,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5861,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z7127,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3446⟩⟩,⟨⟨⟨Z282,Z3684,Z282,Z282⟩,⟨(R u32 Z1210 32),Z5189,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1996,(R (R Z6404 u21 21) u85 85),Z1996,Z1996⟩,⟨Z2840,Z7482,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3873,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1390,Z5360,Z1390,Z1390⟩,⟨Z2217,Z6732,Z2217,Z2217⟩,⟨Z3108,(R (R (R Z7635 u21 21) u85 85) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R Z694 u10 10),Z4742,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1546 96),Z5697,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),(R Z7015 u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,Z7829,Z3318,Z3318⟩⟩,⟨⟨(R u115 Z969 115),Z5053,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5966,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7298,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3553,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1036,Z5083,Z1036,Z1036⟩,⟨(R (R Z1867 u98 98) u116 116),Z6088,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2736,(R (R Z7342 u21 21) u85 85),Z2736,Z2736⟩⟩,⟨⟨(R Z321 u3 3),Z3763,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5256,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2058 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R (R Z7511 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4037,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1420 32),Z5480,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3158,(R (R Z7668 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z749,Z4816,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5757,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z7088,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3359⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3615,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1142 u85 85),Z5136,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1894 u33 33),Z6163,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7411 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z365,Z3821,Z365,Z365⟩,⟨Z1335,Z5280,Z1335,Z1335⟩,⟨Z2110,(R (R Z6489 u21 21) u85 85),Z2110,Z2110⟩,⟨(R (R Z3025 u51 51) u57 57),Z7551,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4389,Z622,Z622⟩,⟨(R u96 Z1458 96),Z5563,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2302,(R Z6861 u101 101),Z2302,Z2302⟩,⟨Z3210,(R Z7705 u101 101),Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4900,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5816,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2456 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3427⟩⟩,⟨⟨⟨Z257,Z3649,Z257,Z257⟩,⟨Z1181,Z5167,Z1181,Z1181⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R Z6302 u21 21) u85 85),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨(R Z2810 u51 51),Z7440,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z405,Z3856,Z405,Z405⟩,⟨Z1362,Z5304,Z1362,Z1362⟩,⟨(R Z2183 u98 98),(R Z6620 u101 101),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u52 Z3066 52),(R Z7597 u101 101),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z658,Z4637,Z658,Z658⟩,⟨(R Z1514 u85 85),Z5669,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2331,(R (R Z6973 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3261,Z7789,Z3261,Z3261⟩⟩,⟨⟨Z923,Z4934,Z923,Z923⟩,⟨(R u96 Z1654 96),Z5866,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R Z7145 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3452⟩⟩,⟨⟨⟨Z288,Z3703,Z288,Z288⟩,⟨(R u32 Z1218 32),Z5211,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z6432,Z2021,Z2021⟩,⟨Z2869,Z7486,Z2869,Z2869⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1398,Z5373,Z1398,Z1398⟩,⟨Z2228,(R Z6740 u101 101),Z2228,Z2228⟩,⟨Z3115,(R (R Z7640 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z704 74),Z4751,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1556 96),Z5706,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),Z7057,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,Z7850,Z3322,Z3322⟩⟩,⟨⟨Z989,Z5059,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5986,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2645 52),(R (R Z7308 u21 21) u85 85),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3508,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u52 Z998 52),Z5064,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨(R u34 Z1819 34),Z6020,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R (R Z7320 u21 21) u85 85),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z295,Z3716,Z295,Z295⟩,⟨(R u96 Z1235 96),Z5227,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u101 101),(R (R Z6450 u21 21) u85 85),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2890,Z7494,Z2890,Z2890⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3883,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1403,Z5393,Z1403,Z1403⟩,⟨Z2235,Z6780,Z2235,Z2235⟩,⟨(R Z3126 u57 57),(R (R Z7655 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5730,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z7065,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3327⟩⟩,⟨⟨⟨Z179,Z3561,Z179,Z179⟩,⟨(R Z1041 u116 116),Z5106,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1874,Z6114,Z1874,Z1874⟩,⟨Z2749,(R Z7370 u101 101),Z2749,Z2749⟩⟩,⟨⟨Z334,Z3771,Z334,Z334⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5262,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2070 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7532,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z590,Z4197,Z590,Z590⟩,⟨(R u32 Z1431 32),Z5531,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,(R (R Z7678 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z765,Z4841,Z765,Z765⟩,⟨(R u96 Z1603 96),Z5764,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z7094,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3620,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,Z5142,Z1154,Z1154⟩,⟨(R u34 Z1929 34),(R (R Z6245 u21 21) u85 85),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2787,Z7422,Z2787,Z2787⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨(R u74 Z1341 74),Z5289,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u34 Z2138 34),(R Z6502 u101 101),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u115 Z3034 115),(R (R Z7567 u21 21) u85 85),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z634,Z4445,Z634,Z634⟩,⟨Z1482,Z5581,Z1482,Z1482⟩,⟨Z2309,Z6921,Z2309,Z2309⟩,⟨Z3232,Z7717,Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4916,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1643 96),Z5833,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),Z7119,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3434⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3668,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1196 u85 85),Z5179,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1977,Z6342,Z1977,Z1977⟩,⟨Z2822,Z7458,Z2822,Z2822⟩⟩,⟨⟨(R u74 Z500 74),Z3863,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1376,Z5330,Z1376,Z1376⟩,⟨Z2204,Z6684,Z2204,Z2204⟩,⟨(R Z3099 u116 116),(R Z7610 u101 101),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z666 u73 73),Z4705,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1523 32),Z5683,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2342 u101 101),(R (R Z6979 u21 21) u85 85),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7808 u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4992,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u34 Z1723 34),Z5879,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2485 112),Z7163,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3531,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1016,Z5068,Z1016,Z1016⟩,⟨(R u52 Z1828 52),Z6038,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2686 49),(R (R Z7334 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z299,Z3735,Z299,Z299⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R (R Z7503 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3973,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1408,Z5407,Z1408,Z1408⟩,⟨Z2239,(R (R Z6794 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3141,(R (R Z7659 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨Z738,Z4776,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5743,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3335⟩⟩,⟨⟨⟨Z184,Z3572,Z184,Z184⟩,⟨Z1121,Z5113,Z1121,Z1121⟩,⟨Z1881,(R (R Z6122 u21 21) u85 85),Z1881,Z1881⟩,⟨(R Z2756 u50 50),Z7388,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z351 u67 67),Z3794,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1309,Z5266,Z1309,Z1309⟩,⟨(R u112 Z2076 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7539 u101 101),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z595 74),Z4237,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1445 96),Z5543,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),(R Z6831 u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R (R Z7682 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z772,Z4859,Z772,Z772⟩,⟨(R u96 Z1607 96),Z5785,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z7100,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3637,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1166,Z5146,Z1166,Z1166⟩,⟨(R u34 Z1937 34),(R Z6262 u101 101),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2796,(R (R Z7427 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z386,Z3842,Z386,Z386⟩,⟨Z1348,Z5293,Z1348,Z1348⟩,⟨Z2165,(R Z6570 u101 101),Z2165,Z2165⟩,⟨Z3044,(R (R Z7573 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z643 u9 9),Z4501,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨Z2314,Z6942,Z2314,Z2314⟩,⟨Z3236,Z7728,Z3236,Z3236⟩⟩,⟨⟨Z883,Z4923,Z883,Z883⟩,⟨(R u96 Z1647 96),Z5849,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z7124,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3441⟩⟩,⟨⟨⟨Z276,Z3677,Z276,Z276⟩,⟨(R u32 Z1203 32),Z5184,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1991,Z6384,Z1991,Z1991⟩,⟨(R u115 Z2832 115),(R Z7467 u101 101),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u74 Z504 74),Z3869,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1385,Z5353,Z1385,Z1385⟩,⟨Z2211,(R (R Z6719 u21 21) u85 85),Z2211,Z2211⟩,⟨(R Z3104 u116 116),Z7627,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z671,Z4733,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5694,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6989,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7823,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5012,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5957,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z7170,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨Z158,Z3539,Z158,Z158⟩,⟨Z1023,Z5072,Z1023,Z1023⟩,⟨Z1851,(R (R Z6056 u21 21) u85 85),Z1851,Z1851⟩,⟨(R u49 Z2698 49),(R (R Z7339 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨Z1254,Z5250,Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R (R Z6462 u21 21) u85 85) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7508 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,⟨(R u32 Z1414 32),Z5453,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3155 u117 117),(R (R (R Z7664 u21 21) u85 85) u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z744,Z4790,Z744,Z744⟩,⟨(R u32 Z1579 32),Z5749,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3351⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3594,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1138,Z5131,Z1138,Z1138⟩,⟨Z1891,(R Z6138 u101 101),Z1891,Z1891⟩,⟨Z2775,Z7396,Z2775,Z2775⟩⟩,⟨⟨Z357,Z3810,Z357,Z357⟩,⟨Z1316,Z5272,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6485 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7547,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z616,Z4289,Z616,Z616⟩,⟨(R u96 Z1452 96),Z5555,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6854,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3206,(R (R Z7686 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z777,Z4878,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5808,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3422⟩⟩,⟨⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R Z1170 u21 21),Z5160,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1966,Z6288,Z1966,Z1966⟩,⟨Z2803,(R (R Z7432 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z401,Z3852,Z401,Z401⟩,⟨(R u74 Z1353 74),Z5301,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2172 74),Z6598,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u52 Z3054 52),(R (R Z7577 u21 21) u85 85),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z652,Z4577,Z652,Z652⟩,⟨Z1508,Z5658,Z1508,Z1508⟩,⟨Z2319,(R (R Z6959 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3251,(R Z7774 u101 101),Z3251,Z3251⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4929,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z7137 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3447⟩⟩,⟨⟨⟨Z283,Z3697,Z283,Z283⟩,⟨(R u32 Z1212 32),Z5192,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1998,Z6408,Z1998,Z1998⟩,⟨(R u52 Z2841 52),Z7483,(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3874,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1394,Z5361,Z1394,Z1394⟩,⟨Z2219,(R (R Z6736 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3109,(R (R Z7636 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z697 u10 10),Z4743,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1547 96),Z5702,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z7033,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7832,Z3319,Z3319⟩⟩,⟨⟨(R u115 Z971 115),Z5056,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z5981 u21 21) u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7303,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3555,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1037 u116 116),Z5091,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1868 u98 98) u116 116),Z6090,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2742,(R Z7345 u101 101),Z2742,Z2742⟩⟩,⟨⟨(R Z322 u3 3),Z3764,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5258,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2061 112),(R (R Z6466 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z7515,Z2988,Z2988⟩⟩,⟨⟨(R Z563 u67 67),Z4109,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1424 32),Z5505,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z6821 u21 21) u85 85) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,(R (R Z7669 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z761,Z4817,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5758,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z7090,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3372⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3616,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1143 u85 85),Z5138,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1896 u33 33),Z6168,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7414,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z372,Z3823,Z372,Z372⟩,⟨(R u74 Z1336 74),Z5284,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6490 u21 21) u85 85),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R u115 Z3030 115),Z7557,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z627,Z4397,Z627,Z627⟩,⟨Z1466,Z5564,Z1466,Z1466⟩,⟨Z2303,Z6882,Z2303,Z2303⟩,⟨Z3211,(R Z7708 u101 101),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4903,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1635 32),Z5825,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2457 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3428⟩⟩,⟨⟨⟨Z261,Z3651,Z261,Z261⟩,⟨Z1184,Z5170,Z1184,Z1184⟩,⟨(R (R Z1973 u98 98) u101 101),(R (R Z6303 u21 21) u85 85),(R (R Z1973 u98 98) u101 101),(R (R Z1973 u98 98) u101 101)⟩,⟨(R Z2813 u51 51),Z7442,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u74 Z496 74),Z3857,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1368,Z5305,Z1368,Z1368⟩,⟨Z2189,(R Z6622 u101 101),Z2189,Z2189⟩,⟨(R u52 Z3067 52),Z7601,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨Z659,Z4645,Z659,Z659⟩,⟨(R Z1516 u85 85),Z5670,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2333,(R (R (R Z6974 u21 21) u85 85) u101 101),Z2333,Z2333⟩,⟨Z3262,Z7791,Z3262,Z3262⟩⟩,⟨⟨Z926,Z4935,Z926,Z926⟩,⟨(R u96 Z1655 96),Z5868,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),(R Z7148 u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3454⟩⟩,⟨⟨⟨Z289,Z3704,Z289,Z289⟩,⟨(R u32 Z1219 32),Z5213,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z6440,Z2022,Z2022⟩,⟨Z2870,Z7487,Z2870,Z2870⟩⟩,⟨⟨Z518,Z3879,Z518,Z518⟩,⟨Z1399,Z5374,Z1399,Z1399⟩,⟨Z2229,Z6744,Z2229,Z2229⟩,⟨Z3119,(R (R Z7641 u21 21) u85 85),Z3119,Z3119⟩⟩,⟨⟨Z705,Z4754,Z705,Z705⟩,⟨(R u96 Z1557 96),Z5707,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z7059,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,Z7851,Z3323,Z3323⟩⟩,⟨⟨Z990,Z5060,Z990,Z990⟩,⟨Z1796,Z5994,Z1796,Z1796⟩,⟨(R u52 Z2646 52),Z7311,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32800 ok32800)
