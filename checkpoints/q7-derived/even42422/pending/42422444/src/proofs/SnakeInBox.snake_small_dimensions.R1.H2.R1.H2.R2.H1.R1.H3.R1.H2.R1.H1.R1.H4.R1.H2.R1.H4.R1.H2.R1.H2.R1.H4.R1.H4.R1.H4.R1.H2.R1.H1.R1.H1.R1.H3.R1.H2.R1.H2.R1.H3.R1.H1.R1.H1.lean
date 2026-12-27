import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26321 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 6641539521041959993372) (lf 1204357) (lf 1204357)) (node (lf 3288703017) (lf 1157503178955145228) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 666609718046916620) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421719) (lf 1107970178648227866) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3154370575) (lf 8855274911780210950174) (lf 3154370575) (lf 3154370575)) (node (lf 94905178124558541550600218) (lf 13288874054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 7305604285601620901902) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 7453376426261984362564) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161560200) (lf 7822338320538517733428) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548465) (lf 115459526115378) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 9933013012) (lf 6376087583) (lf 6376087583)) (lf 3506497)) (node (node (lf 160531650773029) (lf 9372026965513663807564) (lf 160531650773029) (lf 160531650773029)) (node (lf 8560262142083443753096) (lf 666607519023661064) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 11409408042) (lf 136904835670185) (lf 136904835670185)) (lf 3187075))) (node (node (node (lf 581641) (lf 8043555121041219354652) (lf 581641) (lf 581641)) (node (lf 32439284441139) (lf 141296640311308) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 693631316213841932) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 7748524313849688014884) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 9371765736944066543656) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074909) (lf 738678859909857306) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 7305676343195658960910) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375385) (lf 945864780781600838) (lf 3375385) (lf 3375385))) (node (node (lf 120409073868947) (lf 9372080995515052818484) (lf 120409073868947) (lf 120409073868947)) (node (lf 1459212463857270853) (lf 1157562556342026308) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 7748398204264028389396) (lf 778329) (lf 778329)) (lf 3457357)) (node (node (lf 57727649128485) (lf 9298276022413756923988) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 7305604282303086018568) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517037) (lf 127556503011396) (lf 16980517037) (lf 16980517037)) (lf 981891931754414110))) (node (node (node (lf 110512261243017) (lf 8855274910680699322396) (lf 110512261243017) (lf 110512261243017)) (node (lf 103366442524820) (lf 1157540562485264398) (lf 103366442524820) (lf 103366442524820)) (node (lf 102762974726248130400632852) (lf 8560199054298754662412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578857179) (lf 7305793452179133595690) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1243039680132481045) (lf 9372080988917983051816) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341807) (lf 1157536165915082788) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 1125977980355887118) (lf 138003676356811) (lf 138003676356811)) (lf 3178789)) (node (node (lf 121506572230805) (lf 9150485882748046737466) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468220762757857351) (lf 141300801110090) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 9224317874148572020756) (lf 1810641) (lf 1810641)) (lf 3375457)) (node (node (lf 1400875) (lf 88519813898248) (lf 1400875) (lf 1400875)) (node (lf 52232104534031) (lf 945830694041829384) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856700463) (lf 137452510462026) (lf 62129856700463) (lf 62129856700463)) (lf 6862900443329807499280))) (node (node (node (lf 112711552868493) (lf 6862945487022662680606) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 945844442366623764) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587207) (lf 84671925010446) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445881521099733975230) (lf 945849387618811946) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136283269) (lf 8855337970971087274030) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325167) (lf 891806193365336106) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 945833994858676238) (lf 8389369933) (lf 8389369933)) (lf 3227955)) (node (node (lf 855771900802187406) (lf 9298276008120105762874) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 114912455614661) (lf 141304022384756) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876165) (lf 11006263332) (lf 1876165) (lf 1876165)) (lf 3506545)) (node (node (lf 95119232770189) (lf 141296371384328) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480378695822) (lf 909801899304763400) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407239156768820) (lf 7305649328194964455450) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 6641539518842936737816)))) (node (node (node (node (lf 9463472261) (lf 7526983236581629083676) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 738678858970333196) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 90169349013516) (lf 16174948497) (lf 16174948497)) (node (lf 1117028513516011702) (lf 765702103988781092) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 95668115996815) (lf 8043681222930297585694) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001528610987) (lf 14094180434) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 6272631653468280750094) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 909834884250943556) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 9150512901047276126260) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 17247928370) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 6272586620770541846548) (lf 8523604047) (lf 8523604047)) (lf 3195205)) (node (node (lf 125905692598437) (lf 9150548944137946316878) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486237360290627659) (lf 93467615510536) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1117020815994978472) (lf 13153894450) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391869))) (node (node (node (lf 4899086345) (lf 7600869292068403839004) (lf 4899086345) (lf 4899086345)) (node (lf 168229171806259) (lf 1157562552583929868) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056162730178) (lf 738667312084975628) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615707) (lf 909817292064899108) (lf 8389615707) (lf 8389615707))) (node (node (lf 7674638256168252833928) (lf 9150422822457658785832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 945844442769276954) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 765690009360875534) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 8560235117180634153034) (lf 3490073) (lf 3490073))) (node (node (lf 981886983818403986) (lf 9371846809433940754486) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747322053) (lf 1157536168196784198) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 882786895388885012) (lf 761937) (lf 761937)) (lf 3457359)) (node (node (lf 89464347826477860678565896) (lf 9150666042126304673878) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13758980293) (lf 7231862342004387381256) (lf 13758980293) (lf 13758980293)) (node (lf 15369609389) (lf 137452107808836) (lf 15369609389) (lf 15369609389)) (lf 981891933633462330))) (node (node (node (lf 900812294652502148) (lf 8043681221830785957916) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 88520216444942) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 9224317869750525509644) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144052860663316666) (lf 882798992835510314) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99516071190675) (lf 7822230229749414133804) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243487) (lf 90170758905892) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 9224254820455253835790) (lf 138003407790235) (lf 138003407790235)) (lf 3326245)) (node (node (lf 6936696433977169445004) (lf 8043708259921224646714) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117661570228418) (lf 141301337931858) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105561) (lf 93468823470106) (lf 2105561) (lf 2105561)) (lf 3490145)) (node (node (lf 102816082665643) (lf 10805583988) (lf 102816082665643) (lf 102816082665643)) (node (lf 61029271330831) (lf 1107960283043086344) (lf 61029271330831) (lf 61029271330831)) (node (lf 13577380161132323012656) (lf 135254024044626) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 9371756716550672252944))) (node (node (node (lf 112711552966797) (lf 6862972508620426952734) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 141297177231380) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 107761669537806) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056895) (lf 1044928579823796266) (lf 1056895) (lf 1056895))) (node (node (lf 7822230218758660702340) (lf 9298122879135705120814) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516145) (lf 1044928582843695146) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 1107963581578461198) (lf 14832853197) (lf 14832853197)) (lf 3391797)) (node (node (lf 999903581619609742) (lf 8855365006862502707272) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 128107132035271) (lf 7305541231908302716936) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 115459727441956) (lf 66528037642313) (lf 66528037642313)) (lf 3309941)) (node (node (lf 11611234445) (lf 909815644542287880) (lf 11611234445) (lf 11611234445)) (node (lf 5436465169) (lf 1044909887723470856) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511255) (lf 765696606833295386) (lf 69827109511255) (lf 69827109511255)) (lf 7379508360984463310872)))) (node (node (node (node (lf 10000375941) (lf 8043492070646436053020) (lf 10000375941) (lf 10000375941)) (node (lf 11879702673) (lf 882794047046451212) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 111060070252556) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528440393817) (lf 1125990074983792676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1187857) (lf 8043744273325080887326) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261226) (lf 1319022) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384969) (lf 7453223274187839537166) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 1126007667170328644) (lf 3440913) (lf 3440913))) (node (node (lf 1270064576834273307) (lf 9298113875234985246772) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105505) (lf 1157533969039278148) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 7305649324896429572116) (lf 14967070927) (lf 14967070927)) (lf 3342661)) (node (node (lf 1026919682362613892) (lf 9298140911126400680014) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119860459299010) (lf 111059801817096) (lf 119860459299010) (lf 119860459299010)) (node (lf 909355) (lf 15570108466) (lf 909355) (lf 909355)) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 9371756723147742019612) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 17248141326) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929206034056095482002) (lf 76973196328972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8523833403) (lf 1044925281288912932) (lf 8523833403) (lf 8523833403))) (node (node (lf 115459056894099) (lf 9371846801737359360040) (lf 115459056894099) (lf 115459056894099)) (node (lf 16980091067) (lf 765702107411333156) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 882783596854001678) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 111058459934794) (lf 3277083) (lf 3277083))) (node (node (lf 33537051025429) (lf 9371909859828724056118) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670172896167502018) (lf 141300532674630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 663585) (lf 81371645493268) (lf 663585) (lf 663585)) (lf 3293523)) (node (node (lf 15637749925) (lf 9372026973210245202010) (lf 15637749925) (lf 15637749925)) (node (lf 13758980237) (lf 765686706799460360) (lf 13758980237) (lf 13758980237)) (node (lf 131956697825452) (lf 13288456262) (lf 131956697825452) (lf 131956697825452)) (lf 7822104113566684741648))) (node (node (node (lf 42333143965709) (lf 8043708243428550230044) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577405111) (lf 10805739540) (lf 16577405111) (lf 16577405111)) (node (lf 121510330671253) (lf 6272559595874242691086) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658288700) (lf 8560181056392919564330) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117110136283283) (lf 9372026947921477763116) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325111) (lf 1157560355171254308) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 891790798927478798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522857)) (node (node (lf 8117414157133615890572) (lf 9150539925943575281722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 1157562557281550418) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 111061009776666) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309929)) (node (node (lf 1417261) (lf 725157614459142152) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 882780301137838088) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846348531) (lf 135255500439656) (lf 16846348531) (lf 16846348531)) (lf 8043681215233716191248))) (node (node (node (lf 918828892453732493) (lf 6863008537417445982238) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622825) (lf 17248239642) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 127552879132686) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105599) (lf 107759522054194) (lf 2105599) (lf 2105599))) (node (node (lf 10330573028833030774804) (lf 9298276001523035996206) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 466993) (lf 1157560355573907498) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 90169885884436) (lf 16980353237) (lf 16980353237)) (lf 3506491)) (node (node (lf 270361) (lf 9298140907827865796680) (lf 270361) (lf 270361)) (node (lf 128107668906181) (lf 639585917232857096) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098120) (lf 135250937036836) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309943)) (node (node (lf 1433647) (lf 1157552656710696968) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 7305550241306580729868) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 882790196742488090) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7822320290746845429784)))) (node (node (node (node (lf 13221666949) (lf 9371657643955939688476) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 945844441829752844) (lf 16174686381) (lf 16174686381)) (node (lf 133605092925651) (lf 9396191244) (lf 133605092925651) (lf 133605092925651)) (node (lf 136904835801273) (lf 882795694300626980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26939175837705) (lf 9371927861033094037534) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124085) (lf 16510099574) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 738668411999256590) (lf 16711885001) (lf 16711885001)) (node (lf 3178773) (lf 909835983762571334) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 9371927873127721943092) (lf 120407060603027) (lf 120407060603027)) (node (lf 1663171) (lf 1157552660737228868) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 765693303869227028) (lf 17114587343) (lf 17114587343)) (lf 3539273)) (node (node (lf 1425576) (lf 8855419056655101018196) (lf 1425576) (lf 1425576)) (node (lf 42336231399437) (lf 9127755784) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630370142699995178) (lf 16778215474) (lf 1630370142699995178) (lf 1630370142699995178)) (lf 3539327))) (node (node (node (lf 110512261111941) (lf 7379535384781250838556) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716973625493) (lf 1157532865903755278) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 7453376395475658784780) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140467) (lf 909820588183666730) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 46732801155093) (lf 9298239969427482083368) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 882795697723179044) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 1044913185855258638) (lf 121510733373595) (lf 121510733373595)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 9372062982216054931510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670172895966150788) (lf 1157540566511796298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827025) (lf 7748524305053594992660) (lf 1827025) (lf 1827025)) (lf 3359063)) (node (node (lf 15637881001) (lf 9298276037806919712880) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 7748398197666958622728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 127556905664586) (lf 7584211023) (lf 7584211023)) (lf 7379400270195359711248))) (node (node (node (lf 1207006484530069517) (lf 9298140883638609985564) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825639449) (lf 1157515274120101908) (lf 3825639449) (lf 3825639449)) (node (lf 972894631594852500) (lf 7748299121773691174926) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153060609606779068) (lf 8560199070791429079082) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 117108257235077) (lf 9297969756748374245422) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292335) (lf 141298653085738) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 909805197436993550) (lf 6241869853) (lf 6241869853)) (lf 3506477)) (node (node (lf 10551816850933027127310) (lf 9298140900131284402234) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 57730333745221) (lf 17247928430) (lf 57730333745221) (lf 57730333745221)) (node (lf 16242213058) (lf 10335715354) (lf 16242213058) (lf 16242213058)) (lf 3408241)) (node (node (lf 11068316686594672459788) (lf 17248092168) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 999913480378728646) (lf 891787500795248648) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727597867093) (lf 16778215534) (lf 68727597867093) (lf 68727597867093)) (lf 5829873772398985314328))) (node (node (node (lf 2080514063) (lf 7600896314765679738910) (lf 2080514063) (lf 2080514063)) (node (lf 32439015923739) (lf 17248370730) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108004270019068102) (lf 137448483930126) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3187075) (lf 115456103563314) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 7822257255745224917044) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564849) (lf 141300398063666) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 108861583835156) (lf 16980353181) (lf 16980353181)) (lf 3375425)) (node (node (lf 1319065) (lf 9298276015816687157320) (lf 1319065) (lf 1319065)) (node (lf 7969930299079227113608) (lf 7231790284410349322248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 108863060230186) (lf 128108474212521) (lf 128108474212521)) (lf 3449251)) (node (node (lf 12819226795) (lf 141296371925000) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538359) (lf 945840591525789722) (lf 136905775538359) (lf 136905775538359)) (lf 9372080980121890029592))))) (node (node (node (node (node (lf 1597573) (lf 6715326497336932417564) (lf 1597573) (lf 1597573)) (node (lf 3288702993) (lf 1157506477490077708) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 666609718449569804) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 7305676355290286866468) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5301854223) (lf 9150422816960100646942) (lf 5301854223) (lf 5301854223)) (node (lf 103916399583387) (lf 17248600134) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401625) (lf 7453178238191565750286) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 7748524331441874059332) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 9371864822732938641460) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 141301337702450) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 9933062164) (lf 6376054863) (lf 6376054863)) (lf 3522881)) (node (node (lf 160532187643941) (lf 9372062994310682837068) (lf 160532187643941) (lf 160532187643941)) (node (lf 1663051) (lf 666607519426314248) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 11409457194) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3219847))) (node (node (node (lf 581647) (lf 9297933718055750565916) (lf 581647) (lf 581647)) (node (lf 1378133375436881971) (lf 141296640360460) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 120410953375891) (lf 7231862344203410636812) (lf 120410953375891) (lf 120410953375891)) (node (lf 8523849851) (lf 891802893555384356) (lf 8523849851) (lf 8523849851))) (node (node (lf 114910844559497) (lf 7379535391378320605224) (lf 114910844559497) (lf 114910844559497)) (node (lf 8389107765) (lf 1157518573057687578) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 7453250295785603809294) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 945864781184254022) (lf 3408153) (lf 3408153))) (node (node (lf 837756402579759250) (lf 8043618185729653817398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 178125984563269) (lf 909835981346619425) (lf 178125984563269) (lf 178125984563269)) (node (lf 778321) (lf 765693307895758868) (lf 778321) (lf 778321)) (lf 3490125)) (node (node (lf 57728185999397) (lf 9372062998708729348180) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432139) (lf 693629116787933192) (lf 14027432139) (lf 14027432139)) (node (lf 16174915757) (lf 13154238532) (lf 16174915757) (lf 16174915757)) (lf 927848737702264884))) (node (node (node (lf 756688309946753156) (lf 9150422815860589019164) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 101167217803412) (lf 1044923633766301710) (lf 101167217803412) (lf 101167217803412)) (node (lf 102762974726248130400518164) (lf 909804097925365772) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138005018534075) (lf 7453367404769078444074) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1243039680132513813) (lf 7600842279266732589100) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 945846092506480676) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 7305793436785970806798) (lf 138003407855819) (lf 138003407855819)) (lf 3195173)) (node (node (lf 121506572230797) (lf 9298059835337991585850) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 1157560357721391178) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 81371645984788) (lf 2105565) (lf 2105565)) (lf 3408225)) (node (node (lf 3154485291) (lf 88520082333708) (lf 3154485291) (lf 3154485291)) (node (lf 61028197556239) (lf 1044909887320375304) (lf 61028197556239) (lf 61028197556239)) (node (lf 8523735119) (lf 127557442535506) (lf 8523735119) (lf 8523735119)) (lf 8043492064049366286352))) (node (node (node (lf 95118293049477) (lf 8043537107742221467678) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639157) (lf 1157540562887917588) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 90169483231246) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061709118423230) (lf 945849388021465130) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6641530511650192507012) (lf 9371846805035894243374) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114325151) (lf 1157533967294447658) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 9224317870850037137422) (lf 6241755165) (lf 6241755165)) (lf 3277107)) (node (node (lf 999887088878043278) (lf 9372062984415078187066) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 119310502125765) (lf 1157562559697469558) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876133) (lf 107763145932836) (lf 1876133) (lf 1876133)) (lf 3539313)) (node (node (lf 11611234469) (lf 1157532865501102088) (lf 11611234469) (lf 11611234469)) (node (lf 999912930287337614) (lf 9076707886164538376200) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675405039931916340) (lf 738675008666370074) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6862900447727854010392)))) (node (node (node (node (lf 10000343173) (lf 7600770212876601507868) (lf 10000343173) (lf 10000343173)) (node (lf 7583703057) (lf 1157515273583230988) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 9395650572) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 9224137738959569895460) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 113260302041231) (lf 8043699237328807100446) (lf 113260302041231) (lf 113260302041231)) (node (lf 138001528610971) (lf 17248698450) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 738668407570071566) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 909834884653596740) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 9371873829932193398836) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105529) (lf 141303753916466) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 7305604288900155785236) (lf 6375989279) (lf 6375989279)) (lf 3227973)) (node (node (lf 125906229502117) (lf 9298122896727891165262) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416455883) (lf 9127215112) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621220008) (lf 13288128562) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3416479))) (node (node (node (lf 4899151881) (lf 7822230220953321111580) (lf 4899151881) (lf 4899151881)) (node (lf 1482805) (lf 725160913396727822) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 765688905822715916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 909817292467552292) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 9297996775047603634216) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 1157552657918656538) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 765690009763528718) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522841) (lf 945866979804856394) (lf 3522841) (lf 3522841))) (node (node (lf 981886983952621714) (lf 7896134305132256542774) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125907840344261) (lf 1157540566243360838) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 891794094777843732) (lf 729169) (lf 729169)) (lf 3162451)) (node (node (lf 11879653541) (lf 9372062999808240975958) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 7453223270889304653832) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980222125) (lf 111063962566726) (lf 16980222125) (lf 16980222125)) (lf 1144046259834699888))) (node (node (node (lf 900812294652559497) (lf 7822338307344378200092) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424767508531) (lf 141296774578190) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330785941) (lf 1044912087149379596) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135045111048782010) (lf 882798993238163498) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 117108257235091) (lf 8043618180232095678508) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341871) (lf 141298250924068) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 7453376396575170412558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 9298086856935755857978) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646665) (lf 115459526393938) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 10335174682) (lf 1777825) (lf 1777825)) (lf 3514795)) (node (node (lf 11678351531) (lf 137449759055994) (lf 11678351531) (lf 11678351531)) (node (lf 100948774286038799349235726) (lf 7305793433487435923464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161131920359472) (lf 137453047332946) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9371765723749927010320))) (node (node (node (lf 774704907479523460) (lf 8043564129339985739806) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 1157560354097512468) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415315) (lf 108861181181966) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056893) (lf 93466273890346) (lf 1056893) (lf 1056893))) (node (node (lf 7822230220957885309060) (lf 9150566940944269787182) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499769) (lf 1157552658992398378) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 1125977980356378638) (lf 16980353243) (lf 16980353243)) (lf 3359031)) (node (node (lf 1318945) (lf 9371873840927309676616) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 7748263089678137262088) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 127554355527716) (lf 66528037642281) (lf 66528037642281)) (lf 3342709)) (node (node (lf 11611185293) (lf 1157536164036034568) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 74774576218120) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511223) (lf 9076563780872066908186) (lf 69827109511223) (lf 69827109511223)) (lf 7822230218754297856024)))) (node (node (node (node (lf 11074117765) (lf 8855148809891132719132) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 1157532865769537548) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 115458116829196) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528306077753) (lf 7305793448880598712356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 8855419026968287068190) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004373065261210) (lf 2105454) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 7748371179367729233934) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 1126007667170377796) (lf 3457297) (lf 3457297))) (node (node (lf 87421711769747) (lf 9371900851529957670964) (lf 87421711769747) (lf 87421711769747)) (node (lf 9445588753034933305504) (lf 909834887673495620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 7748371182666264117268) (lf 14967038159) (lf 14967038159)) (lf 3211591)) (node (node (lf 1026919682631049348) (lf 9371927887421373104206) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860593516738) (lf 115457848393736) (lf 119860593516738) (lf 119860593516738)) (node (lf 1007691) (lf 901170) (lf 1007691) (lf 1007691)) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 6863008536317934354460) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661720085) (lf 738678859104550926) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 7305793435686459179020) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 1125990074984284196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1220629) (lf 9371864816135868874792) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1157518573728776228) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 891790796242960398) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293467) (lf 115456506445906) (lf 3293467) (lf 3293467))) (node (node (lf 51129237069845) (lf 9298140897932261146678) (lf 51129237069845) (lf 51129237069845)) (node (lf 7822338331541218279556) (lf 1157560357452955718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106390194915959185433296928) (lf 7305793440084505690132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342675)) (node (node (lf 11879653513) (lf 9298276025712291807322) (lf 11879653513) (lf 11879653513)) (node (lf 14027432077) (lf 7231889363602151653384) (lf 14027432077) (lf 14027432077)) (node (lf 138554572898476) (lf 13288505414) (lf 138554572898476) (lf 138554572898476)) (lf 5829873768000938803216))) (node (node (node (lf 42334217707533) (lf 8043735265026314502172) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577454263) (lf 17248190484) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573217476) (lf 666610813532012558) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14020102025499227422780) (lf 891806192090267690) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 86321931657349) (lf 9372080991117006307372) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819325103) (lf 1125990077601628196) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 891790799330131982) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 34636696870927) (lf 9298113878533520130106) (lf 34636696870927) (lf 34636696870927)) (node (lf 40136939708425) (lf 141302814326888) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 115459056353306) (lf 1990885) (lf 1990885)) (lf 3342697)) (node (node (lf 33538124898341) (lf 1157503178686709768) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439695047) (lf 7453376393276635529224) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577880275) (lf 137454523727976) (lf 16577880275) (lf 16577880275)) (lf 9371873810140984098832))) (node (node (node (lf 918828892453707908) (lf 8043600158137004769310) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1531963) (lf 11007172644) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9530359822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105597) (lf 108859033698354) (lf 2105597) (lf 2105597))) (node (node (lf 10330573028833030774792) (lf 9372062977818008420398) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 1125993376136511530) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 93468420816916) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 270353) (lf 9371927884122838220872) (lf 270353) (lf 270353)) (node (lf 119310502109321) (lf 7305550239107557474312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361844068098088) (lf 137449960325156) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3342711)) (node (node (lf 61026049810447) (lf 88519813742600) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416017) (lf 639588120282644492) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 7748524308352129875994) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7822338305145354944536)))) (node (node (node (node (lf 13221798021) (lf 6862945485923151052828) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 1157540562351046668) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 135249326424076) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315055288) (lf 882795694703280164) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 82209907429036952849072140) (lf 9372026940224896368670) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 17248993398) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9224110705267177717774) (lf 16711884953) (lf 16711884953)) (node (lf 3277077) (lf 909835984165224518) (lf 3277077) (lf 3277077))) (node (node (lf 120409073885339) (lf 9150666023434607001652) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 141300398407748) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 7231889370199221420052) (lf 14966972575) (lf 14966972575)) (lf 3293515)) (node (node (lf 1491112) (lf 9150566961834990714964) (lf 1491112) (lf 1491112)) (node (lf 51132458639373) (lf 137448081276936) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517093) (lf 108864805060676) (lf 16980517093) (lf 16980517093)) (lf 878288799225069596))) (node (node (node (lf 92919001391241) (lf 7527109337371195686940) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915996881045) (lf 1157533965415399438) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 7748524300655548481548) (lf 64327403610181) (lf 64327403610181)) (node (lf 139105067229403) (lf 945849385739501610) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 46732801187861) (lf 9372026945722454507560) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 1157532867380150308) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 78072707956750) (lf 122610245066955) (lf 122610245066955)) (lf 3359007)) (node (node (lf 85837127663781805736280076) (lf 9372080996614564446262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 1044946175029739594) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 891794097462362132) (lf 2105567) (lf 2105567)) (lf 3359067)) (node (node (lf 15637749897) (lf 9372063014101892137072) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 765686711228645384) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 13556891722) (lf 7584210991) (lf 7584210991)) (lf 7600761199080276983824))) (node (node (node (lf 1207006484530167821) (lf 9371927859933582409756) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639541) (lf 88520618557460) (lf 8120639541) (lf 8120639541)) (node (lf 990909030104334484) (lf 666610817558544398) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827243729007) (lf 909820591002435626) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117110136316053) (lf 9371756733043346669614) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292319) (lf 882798996258062378) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 909805197839646734) (lf 6241820749) (lf 6241820749)) (lf 3522861)) (node (node (lf 10551960966121102983182) (lf 9371927876426256826426) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 57729259970569) (lf 141303753916526) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908965) (lf 135250265948186) (lf 1908965) (lf 1908965)) (lf 3441009)) (node (node (lf 97318390292645) (lf 1157515273314795528) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 7748542312855034740744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 16509747316) (lf 68727597867061) (lf 68727597867061)) (lf 6862891440528599253016))) (node (node (node (lf 25840603766799) (lf 7822257243650597011486) (lf 25840603766799) (lf 25840603766799)) (node (lf 67623924949035) (lf 1318962) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568621101254) (lf 6051225688587089690638) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3285391) (lf 115456506216498) (lf 3285391) (lf 3285391))) (node (node (lf 119309428007049) (lf 8043618184630142189620) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564833) (lf 108862456250418) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 111060607123476) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 1319057) (lf 9372062992111659581512) (lf 1319057) (lf 1319057)) (node (lf 8560226109437932765320) (lf 7305577260705321746440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 111062083518506) (lf 136905372803273) (lf 136905372803273)) (lf 3473785)) (node (node (lf 11745452175) (lf 1107974028146950152) (lf 11745452175) (lf 11745452175)) (node (lf 16174948559) (lf 7305577262904345001996) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672215) (lf 9224317877447106904090) (lf 140204444672215) (lf 140204444672215)) (lf 6198817663272125448220))))) (node (node (node (node (node (lf 1597587) (lf 6862900449926877265948) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 10805673996) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 9076464693983683182604) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 7453250307880231714852) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 113811198713999) (lf 9297996769550045495326) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001394393259) (lf 13557309514) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 693632415322816526) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 891820485741428804) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 7822347327737772490804) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 141302814277682) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 135249863294996) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 160532187676709) (lf 9372081008709192351820) (lf 160532187676709) (lf 160532187676709)) (node (lf 5302231115) (lf 84671522357256) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621449384) (lf 135251339690026) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3244411))) (node (node (node (lf 1122313) (lf 6862999529118679597084) (lf 1122313) (lf 1122313)) (node (lf 168228903354419) (lf 1157560353560641548) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605092909203) (lf 7305649320498383061004) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827377979483) (lf 891802893958037540) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7674638256168252850316) (lf 8043618178033072422952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 88521021210650) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195803) (lf 7748398200965493506062) (lf 67626341195803) (lf 67626341195803)) (node (lf 3424537) (lf 9076743949046417866822) (lf 3424537) (lf 3424537))) (node (node (lf 981871590655615122) (lf 9297996782744185028662) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 178126521434181) (lf 909835987185123398) (lf 178126521434181) (lf 178126521434181)) (node (lf 778273) (lf 765693308298412052) (lf 778273) (lf 778273)) (lf 3539277)) (node (node (lf 57727112224777) (lf 9372081013107238862932) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 6272631650169745866760) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980418765) (lf 13154287684) (lf 16980418765) (lf 16980418765)) (lf 954870335466537012))) (node (node (node (lf 900803498022609028) (lf 9297996768450533867548) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103366241058964) (lf 1157552657113350158) (lf 103366241058964) (lf 103366241058964)) (node (lf 119311307530437) (lf 945832894944395276) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144052860663513306) (lf 7748515309948968140842) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 10182981059645553180693) (lf 8855220876281263800364) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8523341883) (lf 1157540563961659428) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 7453367389375915655182) (lf 120410684874907) (lf 120410684874907)) (lf 3260709)) (node (node (lf 103914386137229) (lf 9371846811632964010042) (lf 103914386137229) (lf 103914386137229)) (node (lf 113263121064130) (lf 1157562556744679498) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810593) (lf 1125981278891261972) (lf 1810593) (lf 1810593)) (lf 3440993)) (node (node (lf 3959791659) (lf 141296773898254) (lf 3959791659) (lf 3959791659)) (node (lf 61029271330887) (lf 74774173073416) (lf 61029271330887) (lf 61029271330887)) (node (lf 8523735087) (lf 14093762642) (lf 8523735087) (lf 8523735087)) (lf 7822230214356251344912))) (node (node (node (lf 112710479093893) (lf 6862963501421172195358) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639145) (lf 1157552657516003348) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 93468018163726) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061708849987774) (lf 9076743933653255077930) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7822122132367603810436) (lf 9150539919346505515054) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 1157536166317735978) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1044913186258354190) (lf 8389369885) (lf 8389369885)) (lf 3309875)) (node (node (lf 999903581619609754) (lf 9372080998813587701818) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 128106595147973) (lf 76974940848136) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 108862657576996) (lf 15369543845) (lf 15369543845)) (lf 3178869)) (node (node (lf 103915460059277) (lf 891801246032773128) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465229) (lf 9224281838754483224584) (lf 5436465229) (lf 5436465229)) (node (lf 1675407238955171892) (lf 7231889373497756303386) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8043492068447412797464)))) (node (node (node (node (lf 11074084997) (lf 7822131141761518780444) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 765700456734605324) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 107761535320076) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 891802890870865956) (lf 2039929) (lf 2039929))) (node (node (lf 113261375783055) (lf 8043708244528061857822) (lf 113261375783055) (lf 113261375783055)) (node (lf 138001260044443) (lf 15570575464) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120901657) (lf 7231862345302922264590) (lf 8120901657) (lf 8120901657)) (node (lf 3260685) (lf 945863681269973060) (lf 3260685) (lf 3260685))) (node (node (lf 1270046982769180699) (lf 8043735278220454035508) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1450145) (lf 137449758998578) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 693635713857699860) (lf 8523603999) (lf 8523603999)) (lf 3260741)) (node (node (lf 1026919682631073957) (lf 9371909873022863589454) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 981897982156300482) (lf 107761266884616) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1007727) (lf 13556596786) (lf 1007727) (lf 1007727)) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 8043591149838238384156) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 1157506477624295438) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 7231889365801174908940) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727731871803) (lf 945846089083928612) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14161191059) (lf 9371783751342576058408) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 141297579884570) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 9076563774274997141518) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162395) (lf 1044946171607187530) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 9150512902146787754038) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 1157552660871446598) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056857) (lf 945837291111596052) (lf 1056857) (lf 1056857)) (lf 3227987)) (node (node (lf 12416524453) (lf 9372081014206750490710) (lf 12416524453) (lf 12416524453)) (node (lf 14832738507) (lf 738665113061720072) (lf 14832738507) (lf 14832738507)) (node (lf 138554573095116) (lf 115462009143366) (lf 138554573095116) (lf 138554573095116)) (lf 1144052856904466556))) (node (node (node (lf 1155085) (lf 8043699236229295472668) (lf 1155085) (lf 1155085)) (node (lf 65425170161715) (lf 1157560353694859278) (lf 65425170161715) (lf 65425170161715)) (node (lf 117112149942421) (lf 81373390077966) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144052310303523002) (lf 7453376411968333201450) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 99516339626131) (lf 8855364991469339918380) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341855) (lf 90170758955044) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 7748524301755060109326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3457321)) (node (node (lf 8117414157133615939732) (lf 9371873833230728282170) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535120453701) (lf 141301337981010) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 107762474844186) (lf 2105553) (lf 2105553)) (lf 3539297)) (node (node (lf 12483657899) (lf 725156514947497992) (lf 12483657899) (lf 12483657899)) (node (lf 100949364644900102929465358) (lf 7453367386077380771848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145137) (lf 15570157672) (lf 16175145137) (lf 16175145137)) (lf 8043618164838932889616))) (node (node (node (lf 918820095555379332) (lf 7822230222052832739358) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622837) (lf 1157562553120800788) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 111060204470286) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 1107978974741250090) (lf 1056889) (lf 1056889))) (node (node (lf 1253401) (lf 9298140893534214635566) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 141298653577258) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 1125977980356427790) (lf 14832853149) (lf 14832853149)) (lf 3506487)) (node (node (lf 270367) (lf 7896161336625625464904) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 9076428662987640897544) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 11006754852) (lf 62129453998121) (lf 62129453998121)) (lf 3211639)) (node (node (lf 12684992653) (lf 945844441561317384) (lf 12684992653) (lf 12684992653)) (node (lf 7583965261) (lf 1107960283043577864) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 84669777723418) (lf 66528440148023) (lf 66528440148023)) (lf 9371765728147973521432)))) (node (node (node (node (lf 13221601413) (lf 9150296715071022415900) (lf 13221601413) (lf 13221601413)) (node (lf 11879686313) (lf 891801246301208588) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 127552744914956) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955258445145505848) (lf 7453367401470543560740) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26939175854093) (lf 9150566932148176764958) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126003273486385306) (lf 1319028) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564368585) (lf 8560027918612425900046) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 7748542346939895201862) (lf 3490065) (lf 3490065))) (node (node (lf 120407194837147) (lf 9150566944242804670516) (lf 120407194837147) (lf 120407194837147)) (node (lf 1614019) (lf 1157536168062566468) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 738671710131486740) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 12282355881) (lf 9372062995410194464846) (lf 12282355881) (lf 12282355881)) (node (lf 1679437) (lf 127552476479496) (lf 1679437) (lf 1679437)) (node (lf 1007659) (lf 950322) (lf 1007659) (lf 1007659)) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 8043600157037493141532) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987297813) (lf 1157515273717448718) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 882782500161093644) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255135803) (lf 882798990016790570) (lf 8255135803) (lf 8255135803))) (node (node (lf 29139004497941) (lf 9298140890235679752232) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 90170758414372) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 909805195020877838) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 1126015363751723090) (lf 3391773) (lf 3391773))) (node (node (lf 33537051025421) (lf 9371927874227233570870) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 1157562556476244038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827037) (lf 882786898207604756) (lf 1827037) (lf 1827037)) (lf 3391829)) (node (node (lf 15637815465) (lf 9372063002007264231514) (lf 15637815465) (lf 15637815465)) (node (lf 13758931085) (lf 7305676339897124077576) (lf 13758931085) (lf 13758931085)) (node (lf 138553767592108) (lf 137452242026566) (lf 138553767592108) (lf 138553767592108)) (lf 6641530507245635469328))) (node (node (node (lf 42334217805837) (lf 8855419025868775440412) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682408119) (lf 725164212334313492) (lf 135252682408119) (lf 135252682408119)) (node (lf 8117540287063797563540) (lf 7231790287708884205582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020102025498824769596) (lf 891806192492920874) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 99516339658901) (lf 7822230230848925761582) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325087) (lf 1157562554194542628) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 7748542316153569624078) (lf 6241869901) (lf 6241869901)) (lf 3326251)) (node (node (lf 52228882915343) (lf 8855419042361449857082) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 141302814376040) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 127553684439066) (lf 1876163) (lf 1876163)) (lf 3506539)) (node (node (lf 24741897609229) (lf 1157506477221642248) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 7748524298456525225992) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 950382) (lf 16846315731) (lf 16846315731)) (lf 9372026932528314974224))) (node (node (node (lf 7527046286980976582788) (lf 7379535385880762466334) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 34638576050203) (lf 11408850977) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917878962176198) (lf 9530408974) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105593) (lf 108859436351538) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107194376) (lf 9372080992216517935150) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 1125993373989027882) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9932521492) (lf 16980353229) (lf 16980353229)) (lf 3211583)) (node (node (lf 1319071) (lf 9298239987019668127816) (lf 1319071) (lf 1319071)) (node (lf 128106595131529) (lf 81372987424776) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 11408916522) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3408249)) (node (node (lf 11879702699) (lf 141296371875848) (lf 11879702699) (lf 11879702699)) (node (lf 7583965201) (lf 9224011624975863758860) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 891797396399898650) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7822347312344609701912)))) (node (node (node (node (lf 7231862348606289805445) (lf 8043537106642709839900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686377) (lf 1044923633632083980) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 137448349712396) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302006923448) (lf 9224254832549881741348) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 82209907429036952849072136) (lf 9372080983420424912926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 16778535034) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 765690005334343694) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293461) (lf 9076707920249398837318) (lf 3293461) (lf 3293461))) (node (node (lf 102815008776339) (lf 9372026952319524274228) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 141300398456900) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 7305676346494193844244) (lf 17114587295) (lf 17114587295)) (lf 3375437)) (node (node (lf 1491118) (lf 9298239993616737894484) (lf 1491118) (lf 1491118)) (node (lf 12249052440094493458444) (lf 6272586614173472079880) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175112365) (lf 111063828348996) (lf 16175112365) (lf 16175112365)) (lf 981891931620196380))) (node (node (node (lf 110511187435657) (lf 7822257242551085383708) (lf 110511187435657) (lf 110511187435657)) (node (lf 846777897163456660) (lf 1157536164438687758) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327672045637) (lf 891789699415851020) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067229371) (lf 93465870745642) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1243022086335823893) (lf 9298275998224501112872) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16980091037) (lf 1157533966891794468) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 78073110609934) (lf 138003676356819) (lf 138003676356819)) (lf 3440927)) (node (node (lf 85837127663781805736230924) (lf 8043681238323460374586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 1157552661139882058) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 891794097865015316) (lf 1826977) (lf 1826977)) (lf 3391835)) (node (node (lf 128104447385737) (lf 9372081028500401651824) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 9224137723566407106568) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 13556940874) (lf 69826572574799) (lf 69826572574799)) (lf 7822122127965194256400))) (node (node (node (lf 95118293082253) (lf 9372026939125384740892) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825541145) (lf 141297176690708) (lf 3825541145) (lf 3825541145)) (node (lf 990910679573102740) (lf 666610817961197582) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 115457138711704186634616894) (lf 9076707904856236048426) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117108525670533) (lf 8043618181331607306286) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325175) (lf 1157532867782803498) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 9224281842053018107918) (lf 8389369941) (lf 8389369941)) (lf 3162419)) (node (node (lf 10551960982613844549646) (lf 9150666026733141884986) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 99135754527527676485877768) (lf 141304022384750) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 137449289236506) (lf 15638241477) (lf 15638241477)) (lf 3457393)) (node (node (lf 11879686315) (lf 765700456466169864) (lf 11879686315) (lf 11879686315)) (node (lf 936862535504150670) (lf 8560199052099731406856) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 66528305913909) (lf 16778215540) (lf 66528305913909) (lf 66528305913909)) (lf 7379400274593406222360))) (node (node (node (lf 43432789811215) (lf 7896044219945569435678) (lf 43432789811215) (lf 43432789811215)) (node (lf 67623924949019) (lf 2105394) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568553951430) (lf 6272586617472006963214) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 7785529394) (lf 3318163) (lf 3318163))) (node (node (lf 972878685320454292) (lf 7822320306140008218676) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105535) (lf 141300532297778) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 115458653700116) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 1351717) (lf 9372081006510169096264) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 7453151213295266594824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 115460130095146) (lf 136905372803241) (lf 136905372803241)) (lf 3506553)) (node (node (lf 12819226767) (lf 1125988426656464904) (lf 12819226767) (lf 12819226767)) (node (lf 14027448465) (lf 7748299120674179547148) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672183) (lf 1044919783328120858) (lf 140204444672183) (lf 140204444672183)) (lf 6346391615862070296604))))) (node (node (node (node (node (lf 13020315780) (lf 7379409283991684235292) (lf 13020315780) (lf 13020315780)) (node (lf 3288670225) (lf 17248124940) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 84671790792716) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 8560054952304818077732) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 113811198828687) (lf 9371783745845017919518) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 17248632906) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 9224065669270903930894) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 891820486144081988) (lf 3514795) (lf 3514795))) (node (node (lf 50029859676187) (lf 8855364995867386429492) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 17247879218) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 137448886583316) (lf 6376054815) (lf 6376054815)) (lf 3178821)) (node (node (lf 99517413531813) (lf 8043744299713359953998) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107537483) (lf 90169080578056) (lf 6107537483) (lf 6107537483)) (node (lf 1080992018976014504) (lf 137450362978346) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375485))) (node (node (node (lf 1677860873) (lf 7527082315773431414812) (lf 1677860873) (lf 1677860873)) (node (lf 168229171789875) (lf 1125988426924900364) (lf 168229171789875) (lf 168229171789875)) (node (lf 133605361344659) (lf 7748371178268217606156) (lf 133605361344659) (lf 133605361344659)) (node (lf 69827377979451) (lf 8560199067492894195748) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674638256168252850312) (lf 8855274917277769089064) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 141297579343898) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 8560054940210190172174) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473689) (lf 108859436679238) (lf 3473689) (lf 3473689))) (node (node (lf 981886983952629915) (lf 9371783759039157452854) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 178126521466949) (lf 909835985037639750) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 9224137730163476873236) (lf 761945) (lf 761945)) (lf 3359055)) (node (node (lf 10920940896786848227336) (lf 9371927891819419615318) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 121509793849541) (lf 738665109035188232) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980418733) (lf 135253084520516) (lf 16980418733) (lf 16980418733)) (lf 1144021519950659638))) (node (node (node (lf 900812294115631236) (lf 9371783744745506291740) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 846777897163456660) (lf 141296774529038) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307530389) (lf 9076743917160580661260) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144052860663513274) (lf 8560172049193664806954) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 86321931657363) (lf 9371729710346070769708) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228309023) (lf 1157552658589745188) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 882783599672721422) (lf 138003407855771) (lf 138003407855771)) (lf 3309861)) (node (node (lf 121506572181645) (lf 8043699252721969889338) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661167575234) (lf 1157552661676752978) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777873) (lf 90170288537626) (lf 1777873) (lf 1777873)) (lf 3473761)) (node (node (lf 1342104577880981547) (lf 17247928353) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197523471) (lf 74774575726600) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 14093811794) (lf 69826438094895) (lf 69826438094895)) (lf 8855247882485865283600))) (node (node (node (lf 112711552835717) (lf 8043555122140730982430) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639129) (lf 141297177182228) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822150) (lf 9529868302) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2105473) (lf 1044928579421143082) (lf 2105473) (lf 2105473))) (node (node (lf 7822230220957885309074) (lf 9298113871936450363438) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516153) (lf 1157540564364312618) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 78073111101454) (lf 14832853205) (lf 14832853205)) (lf 3326259)) (node (node (lf 8191210140627843104910) (lf 9371864833728054919240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 110514274869385) (lf 6272523563778688778248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 111061680865316) (lf 1908841) (lf 1908841)) (lf 3277173)) (node (node (lf 12684992683) (lf 1157533965012746248) (lf 12684992683) (lf 12684992683)) (node (lf 5436465225) (lf 945830695921139720) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 8560054946807259938842) (lf 2023543) (lf 2023543)) (lf 6862999526919656341528)))) (node (node (node (node (lf 13221568645) (lf 7895918118056491204636) (lf 13221568645) (lf 13221568645)) (node (lf 11879702697) (lf 88520081686540) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 108861046964236) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440393833) (lf 90167335862308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113261375897743) (lf 8043735266125826129950) (lf 113261375897743) (lf 113261375897743)) (node (lf 855787295844155546) (lf 17248878696) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384981) (lf 7305649321597894688782) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 107759925051460) (lf 3293453) (lf 3293453))) (node (node (lf 1270064574955225115) (lf 9150539922645040398388) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105521) (lf 141304022384690) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 7231862348601457147924) (lf 14967070935) (lf 14967070935)) (lf 3293509)) (node (node (lf 1026915284316102788) (lf 9150566958536455831630) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113263389532354) (lf 108860778528776) (lf 113263389532354) (lf 113263389532354)) (node (lf 909387) (lf 14093533234) (lf 909387) (lf 909387)) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 8855247889082935050268) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 10805690382) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206032956583854226) (lf 7305676342096147333132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8523833435) (lf 945846089486581796) (lf 8523833435) (lf 8523833435))) (node (node (lf 14161240211) (lf 9298059825442386935848) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 1157562553523453978) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 9224137726864941989902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 1044946172009840714) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 9371900852629469298742) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 141300532625478) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056849) (lf 81371242840084) (lf 1056849) (lf 1056849)) (lf 3277139)) (node (node (lf 11342749833) (lf 9298239996915272777818) (lf 11342749833) (lf 11342749833)) (node (lf 121509793849485) (lf 9224110701968642834440) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573095084) (lf 127556637229126) (lf 138554573095084) (lf 138554573095084)) (lf 7379382255796850196496))) (node (node (node (lf 24740957921293) (lf 7822347314543632957468) (lf 24740957921293) (lf 24740957921293)) (node (lf 1396180759832100919) (lf 1157562552718147598) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 119311307415701) (lf 6051198666989325418510) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 7748524317148222898218) (lf 2072701) (lf 2072701))) (node (node (lf 117108525670547) (lf 9371873825534146887724) (lf 117108525670547) (lf 117108525670547)) (node (lf 96114251522628260181950494) (lf 141298250973220) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956933029675162) (lf 8560181040999756775438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506473)) (node (node (lf 8117414157133615939724) (lf 8043735281518988918842) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964805) (lf 1157560358258262098) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 108861986488346) (lf 1712289) (lf 1712289)) (lf 3211625)) (node (node (lf 12483674283) (lf 1157502079175065608) (lf 12483674283) (lf 12483674283)) (node (lf 114912858300615) (lf 7748515291257270468616) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011328954544) (lf 15570206824) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7822320286348798918672))) (node (node (node (lf 918828891648401540) (lf 8043591150937750011934) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416524441) (lf 10805788698) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 115458251046926) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056881) (lf 945863679390810162) (lf 1056881) (lf 1056881))) (node (node (lf 10330428900450345582600) (lf 9371927869829187059758) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 499745) (lf 141298653626410) (lf 499745) (lf 499745)) (node (lf 14832804045) (lf 84672327663636) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 270365) (lf 9371909869724328706120) (lf 270365) (lf 270365)) (node (lf 128106595147913) (lf 78074452492296) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 11006804004) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 6936768500368374268044) (lf 1157540562082611208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 1125974681821495304) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 7305793443383040573466) (lf 69826975031351) (lf 69826975031351)) (lf 8043618169236979400728)))) (node (node (node (node (lf 11074183301) (lf 9297870667660967264284) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 1157533965281181708) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 9396142092) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 7748515306650433257508) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44533509398543) (lf 9298140884738121613342) (lf 44533509398543) (lf 44533509398543)) (node (lf 1126004372998013082) (lf 2105460) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16711885013) (lf 738668411596603406) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 8560199086184591867974) (lf 3522833) (lf 3522833))) (node (node (lf 102814874558611) (lf 9298140896832749518900) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630403) (lf 1157540566109143108) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 738671710534139924) (lf 14967038111) (lf 14967038111)) (lf 3490121)) (node (node (lf 12215238824) (lf 9372081009808703979598) (lf 12215238824) (lf 12215238824)) (node (lf 51132458688581) (lf 9127706632) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 16509747250) (lf 614443) (lf 614443)) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 9371765730346996776988) (lf 110510650499205) (lf 110510650499205)) (node (lf 93091568025198314593222676) (lf 882794047180668942) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 882782500563746828) (lf 46734814781461) (lf 46734814781461)) (node (lf 13946306041455445753914) (lf 891806189405749290) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 46731190542357) (lf 9371927866530652176424) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 141298250432548) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 945833992576712718) (lf 138003542139083) (lf 138003542139083)) (lf 3473693)) (node (node (lf 51129237069837) (lf 9372026953419035902006) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412670170696942895236) (lf 945866983227408458) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827033) (lf 7453376399873705295892) (lf 1827033) (lf 1827033)) (lf 3424597)) (node (node (lf 12416524425) (lf 9372081016405773746266) (lf 12416524425) (lf 12416524425)) (node (lf 14832738445) (lf 7453250292487068925960) (lf 14832738445) (lf 14832738445)) (node (lf 8523751535) (lf 115462277578826) (lf 8523751535) (lf 8523751535)) (lf 6862891436130552741904))) (node (node (node (lf 1207006483456327693) (lf 9150566931048665137180) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825655833) (lf 738678859507204116) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573217428) (lf 7305577264003856629774) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16980599005) (lf 7748542331546732412970) (lf 16980599005) (lf 16980599005))) (node (node (lf 117108525703317) (lf 9150395804158429397038) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325179) (lf 93469293297706) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 8560199055398266290190) (lf 8389369947) (lf 8389369947)) (lf 3391789)) (node (node (lf 52231030431771) (lf 9150566947541339553850) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729796874309) (lf 1157562558757945448) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 10335666202) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 11068316686594672508940) (lf 10805641224) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 122609439694991) (lf 891787500392595464) (lf 122609439694991) (lf 122609439694991)) (node (lf 137455464243410) (lf 16509747310) (lf 137455464243410) (lf 137455464243410)) (lf 9372080975723843518480))) (node (node (node (lf 1171471) (lf 7527109338470707314718) (lf 1171471) (lf 1171471)) (node (lf 67624193450011) (lf 11409825834) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108007568621101266) (lf 135249460641806) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105585) (lf 111058056986674) (lf 2105585) (lf 2105585))) (node (node (lf 101715094446217) (lf 9371765743541136310324) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564857) (lf 1157562554597195818) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 107762072190996) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 1319069) (lf 9372026963314640552008) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443769540) (lf 6272559592575707807752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 107763548586026) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3424633)) (node (node (lf 11879702671) (lf 88519813791752) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 81373255860236) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672243) (lf 8560199061995336056858) (lf 140204444672243) (lf 140204444672243)) (lf 9372026936926361485336)))) (node (node (node (node (lf 122889) (lf 6862963500321660567580) (lf 122889) (lf 122889)) (node (lf 16174686353) (lf 1157552656979132428) (lf 16174686353) (lf 16174686353)) (node (lf 133604958691475) (lf 693631311784656908) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058409375531192) (lf 7453376408669798318116) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 82209907429036952849055752) (lf 9150395800859894513704) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 17249026170) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 7231889366900686536718) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 8560235114981610897478) (lf 3326229) (lf 3326229))) (node (node (lf 120409073901723) (lf 9372062981116543303732) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459212463857270853) (lf 1157560357318737988) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778333) (lf 7453250299084138692628) (lf 778333) (lf 778333)) (lf 3391821)) (node (node (lf 1384489) (lf 9372026969911710318676) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493409292) (lf 693629112761401352) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517069) (lf 115461874925636) (lf 16980517069) (lf 16980517069)) (lf 878304192522305566))) (node (node (node (lf 110512261177481) (lf 8043618171436002656284) (lf 110512261177481) (lf 110512261177481)) (node (lf 103366442524836) (lf 945844441963970574) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135043605) (lf 891789699818504204) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 93466273398826) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1243039678521868309) (lf 9372062974519473537064) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228341815) (lf 909817295487451172) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1107963581577969678) (lf 122610245066907) (lf 122610245066907)) (lf 3490079)) (node (node (lf 86322065875085) (lf 8855337977568157040698) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839069255) (lf 141300801060938) (lf 5839069255) (lf 5839069255)) (node (lf 1810649) (lf 945837292990906388) (lf 1810649) (lf 1810649)) (lf 3318163)) (node (node (lf 8560118009301034107016) (lf 9372081032898448162936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 43435743043599) (lf 882780298319118344) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 135253487173706) (lf 69826572574767) (lf 69826572574767)) (lf 8043483056850111528976))) (node (node (node (lf 112710479126669) (lf 9372080982320913285148) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639529) (lf 1157536164841340948) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 9224038647673139658766) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186097745982) (lf 8560235099588448108586) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117110136348821) (lf 7600959373956556062766) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226783) (lf 891806195512819754) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 945833994456023054) (lf 6241820701) (lf 6241820701)) (lf 3195187)) (node (node (lf 105014032031887) (lf 9298239979323086733370) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485861384) (lf 141303753916532) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 93469494558756) (lf 15638241445) (lf 15638241445)) (lf 3482023)) (node (node (lf 103915460059301) (lf 1157518571849728008) (lf 103915460059301) (lf 103915460059301)) (node (lf 999913480378728590) (lf 909801898902110216) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727329169461) (lf 7231862351899992031258) (lf 68727329169461) (lf 68727329169461)) (lf 8043483061248158040088))) (node (node (node (lf 43433863553039) (lf 8043618172535514284062) (lf 43433863553039) (lf 43433863553039)) (node (lf 67623924883483) (lf 13154656324) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401673) (lf 693632411296284686) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 137447141654578) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320454280) (lf 9150485879449511854132) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 141300800766002) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 127553281785876) (lf 8523604059) (lf 8523604059)) (lf 3473729)) (node (node (lf 1315079681447624741) (lf 9371900864724097204300) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8560262142083443769480) (lf 7748299118475156291592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 127554758180906) (lf 132506789159081) (lf 132506789159081)) (lf 3539321)) (node (node (lf 855780697969082510) (lf 725157614727577612) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432137) (lf 8559955859918876213260) (lf 14027432137) (lf 14027432137)) (node (lf 136905775308983) (lf 84670180868122) (lf 136905775308983) (lf 136905775308983)) (lf 6420178592157042720796))))))
set_option maxRecDepth 524288 in
private def p26321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19cc2d685af0ce2150c18883050a621cd441b806902a11cd622186710cea24e433b89370ce624ec333854906220c2c27282a90caa12043c482f104be098434088a10fda1d6408085cb00820fc449445318ce219d449c8673127615242a185d908ae24ba240c2a909ca185c32a877508831e2c3c444198cee19cc2d685af088619c433a8939126e24ec333854306220c1449388a104be082420c80b30882120430b87750eee1a0434187890eb6172c29483f50caa1f2c15480611ea9120620c80b30ce219d449c854906220c2c24680fd0fd9110620c80b30ce619c433a893912760c2c18285db048223da20cc6710cea24e449388a104be102c33b86730b5a16bc221893b0cce1524188830b088224bc7ab8f590832185c2ed88f7090214c436687cb005a1fb406d81008d9b1534188830f0e6914c633b86750b0a27c2240c6710cee24dc10486751272097c2218667004a06a436586cd0d061a143ad86a70b9614c41f883f501ea24a43e5803d0fd9106633386730ce224ec33a89390886102c49388a104be110449787a7090224c420c85589eb319c433b8937041219d449c825f0ce616b42d784430cce1534188830f0eee1dec34186850eb61b342e581a907ea00943e5873580c202a2220c5d9090a137430b84410e6a1dd27abc9270cee19cc2d683950b5e074422186710cea24e449d892f1ea629942268b551632176c7a1cf43064d3d4e33a86770b093d1618f8f438e223be40c24f018d8e1c3e39f870e8d931b247808326924f19dc33985af0ce219d449c893b06163c2c47b87378bb62a5a221c4430ce219dc49b8675127215ac45085670ce624ec3d3830f06161cdc2d78f0b11ee176c7a281bf0d5a15640ce8f430baa249a7a2c6710cea24e4339893b0cee24dc2b588a106161cdc2d78f0b11ee176c58484430ad224a401c81af1e89249e7a589269e8b19c433a89390ce624ec47b85db0f4e2b3c1168ed114d11cde22186710cee24dc33a89390ad224a42b588a10ace19cc49d854d0a920c2c18285610ac60e0411f803911ee176c5848acf045a29a40568f44888719c433b89370cea24e42b489290ad622842b386731276199c2a685490a860c2c18284430ac2158c2298381047e24bc012804111ee176424284dd0fda0a8c12d89c70caa02e43c980f50d571a2435544438ce219dc49b8675127215a4494856b114219cc49d86670a860c4418583050b5e16b478588f70bb60a8c7a9831d076a0ca4497848509ba19543c686830e6e110c05980bb1eab054441b4f538ce219d449c8673127623dc2ed8b4d0cee24dc2b489290ad622842b3854d0a92150c2298b1d070224bc21b8039008229a407580e900d23d1a7a8c3b500d93d3e01c800694d729ac3078a649e9b0c1418582409e972d84577827b16113d262ed823f11ed3d1e2a18311060a0544055814e9e8b19c43d380069e8719dc339830505fa154c2ea8efb05213d062a68549002a00241c04f3f815e001a79ec23503093cee33b86730b59208e2be861e854f0a9c14f829b10450a9e40f82a710893ce6336848109f614ca1a4c31706913cce1ff8f329e373c6c09e4f37822e001a79ac2b502ee033408c814c9e6305dc2768f309e670ca41bc4f318a221542791c49508ad284e18a83f90a223cac79185510716125419c4a119422284c1894f2f8ba20952796c32909de0ee2795c4e709d20ce2794c38b07b53c9e05580e28df71bec1794f2387f23c8c2a84f25862a0cda791c36307b53c8618b80069e3f1a243a64f1d8d061dda78dc5330d6a1e2c3a146d78f161b5a78cc17709ee01a40a747358f161cd23a4c6870e9214ca78bc2a71e2b13840ec839f0db21c8e3a587228f2b1e5c3ca46af8e5a1dbc3574ab995762ae41894f138aba0cda788c5810c3d3c3e10a82b3030e28265058a0906252b4e5698ad506253c0e0bc8f030a920c4a786c5d10ab13c2e0c382b3047d3c262ad85589e0f0ca41c04ad795b22b5c1894f0585a20a3a11cc239035a0642781c17901fd05860ba82d502c1229e15488a691530c641c946ef8f2e1bba453c66b09ca0bcc09e86fb11471e2c35a478585e61d743af86fe8e631dbc3c241e183c201aa393c7970e711b563cb87268cfb1cc42f2867d0ed118a633986710c5218ac3188635136d18be33b86751152228c2b488a68c5319cc338862f12b618a44b2462f8c5e188c4ac467f8cfe1b52780c67f0e213bfe00780069dfb005c0034efb839216ba77cc67f0d913bde1ca83269deb15842ac4ef38cee19cc4a94ef1863200541d583389ddf19dc33983ab0b593bb62098eeb864e3ba6383872a9dbf006400346ad8cee19cc76f40e181c203460688006822304bc08880c30d5a1a663c086989dcf04bc0884ee58bb61764771c2271dae104a770c73f0e611cbe3ab872e9dbf078c2d74edd86ca160a33dc67b0e5e10524a9c3a90b59254633a867312a2176c4a94edb8e62104a76cc41504523b5e398873f0dc92d7e2b08b5f086a2c7a76ac0b914d13b4e09780c29da302b40034ecf845e3b367638ecb830a1b74764c7810d813b1e11782269d8b1d5c3714ec38b1e164457249958bda265238dc73f0e353b0600a80068e0f1e043834ebf8cea19c423886049d7b04bc02d4ebb8012001a389c7830e251b4e3b786d29d7311d43024eb78cee19d42b7856d1235) (q (ReplayFast.packedGroup 6 0x1ad4006817d0e6e1a0437486730ce219dc4de82a90cea26ec11b891d035e19dc33a80491162162c06d8a64846f176c12d82368d6b1cdc34086b50ce619c433b89bd09ca05bc064867513761534188830f01521f547bf899f1f06176c48e8f031622013c4688187116625dc7aa80db1f0122ce06486710cee1534187831101521f5433989bd09ca05bc39b86810d6a3c0c588805111663dfc4cf8549140e3c1a781c6770ce23dfc4cf854d061e0c4406480a90faa1c7c35a8673137a13942a4854301663c0c22e831d065222cc02883ef073d3e0e33b86710e6e1a043c48673137a0aa427286670ca93c0e338867706220c2c2a480b302021fdc05a891d0a9a0c3c06480a90faa25dc7aa8f03030e013c4684f818ce219dc2a6830f0622032405487d50a920c2c08089d5005e1fda7bfc6710cee1e2433989bd0552139433a89bb0cce3c562ec86549e0719c433b854d061e0c4406480a90faa19cc4de82a909ca05bc2a4830b027a273c059802f02021fda503c55f0ce219dc2a6830f0622032405487d50e6e1a043c48673137a139433a89bb0cce1614503804f11a2061c3d3891c8e6f19cc3388677137a0aa40b780c90cea26ec2a685490a860c4418786a30e6e247415187f7091a098407980f1004a02cc05b80a9133e1f54016802f117625dc781817d030e2344027845d04060c7419488b307de3c52781c30b060a091a151c54906220c2c07e82a3152d1cde33986710cee26f433a87371375032633986710cee26f433a89bb01923c0a535c17109ca02d4588476d94d629a2343c1710ed9032633886771e9a19cc4de80c9133e137434340c98ce219dc06487ab01a13df62f38254938f1de435240c98ce219dc06487f70026004400a86730ce219dc4de8675137615242a1830b060a271a7bacf7516613dee0088f669e071cdc48e4ed58dfa0bca556c54306220c14089814c938f1174123899f1daa24724d8c55d0b05226e0b880f5013e1bae35287790d21037e4cf80df12391a1e05986710cea19dc4dd80c90fee09842468171009a19cc4de8a9701e217642ed86a3133e247434080df0d6a2c4442e46518abe160a151c6730ce219dc4de8675137617642ed899f01b62472065c7970dd50326187830b060a0bf47818009009a19dc33887ab000e0c44185854901fa02cc33986710cee26f433a89bb0cce150c29d82fd015602b406580c9018e05944cf891d10ba226c26e85d90546271c5888aad0d72041c34389b10f22133c31086509ef31df47bbc74b0d513dd64fc8353163900c62b68030965b240c0f74b11855204f23d3c5db0f4d1d66596875916220d5458c4f7383f63d6e7a2819c916319dc33888b10ad23d6a458c6770ce222c44bb49398ad624e2368c6770cea1b427b8c5331edf1a943bc87449edb156c7a446858d0a1a4a7b5c0d3000d1aee3cb86ba9ed3152429d80ad08e93d9e05580069ecb25fc1bc4f6380320ce23b6c0f5114204f2360c7830ed919e633c86c103013d862088ed79dae08927afc3df06913d76208833f06492cb63ac835b16593c0678083249eb715bc45d48b18ad622c2018c03113e13d6633986710cea26fc33b89bd0a9a15241c0897d0ad200bc4f84f578cea19cc33889bf0bda26b2596c35316593d5633b86750b1619c44dd87f7117625dc2b7803313e13d2633b86750a9a15241bc85829e8b0c2c17e82549dab176c76a4ad193020c8a4c1c32713033c040c1497f8cee19d44b3c1bb0b091a263448696927300b44f8493784920892497c54d06220c3c01f80a89207157c33b867503621612459c903045619cc33b85b303a219c433a8983130a26042a685490a8622cc2ec897f125e3cec2a9855b0ac2114c49b860f0ad2259c1bb8ebf163e3d145684937958e3d0c58c492f8ce6240c33b85b3031616b2459c9030ce619dc2d986710cea260c4c0892f030e062c459856b0b0a2d52481c6730cee19c433a8983130a260448185db125e24d62b185ac926302bc22b492f8ce619dc2d981d1159e3cec2ad856116aa2c742b4856b12530c8c493cf01030123de1858305047d228635a878b0d451fb633986770fd920de342875c8fdb156c2d647cb8cee19d45aa8acf037a162a3bac6750ce2181a3acc9e713c60d444f8473583d616ba368c55b0b051b3618e868381661172298c6890da112b62a48311061603f2221c0ad0833004400343f180ce001a06ac6710cea24e4339893b06160c1422180d50ac6156c7a48b5481ab19c433a89390cee19cc2a485430b5a106406a8485091224bc494832908a5035620c86770ce616b43388675127224ec33385490a8614ec29880b301aa17642ed892f11ee114c06d80df07521fb441b817109ca0aa41f886810d6a1e2409c86530206133449a84ab095a2ce21f8c6710cea24e413081710d4603c206ac5310166110c3388675127219dc49b86731276199c2a68311061e035441b816f09ca0aa4240865505e2097c13087890f2222843f686810d0e1d6435c85cb027a0fc41fa804d12521f2c02080a881ab14c405986770ce616b42d784430ce219d449c89370cce1cd430b87750eee1df434086830d0e1e243ad86a901aa1fb40b880f5004a1b343e580d784160fd42e540d58ce619c449d866701ae035449788f709ba1e9e15186548e6b098412d87ed01aa23da298c4190cee) (ReplayFast.packedGroup 6 0xf6c4cb807d147a28ec1de8a4694a70eac03640cf8ce619c4032885f009a15341878311007a029c3eb8675137e03242a4853b061604043fc80cf0ef60c7445d897d06fe1574529802d118201d4516807d132e3bbc1ed4a53807a19c4339854d061e0c4405387d700ca217c3bd8549019219d44df804d061604043fc831d117625f41bf855d019e19dc4ea80750b0922ee24683f5041605cc2b4802f013e0d7c34b87050e311dee338867306220c2c2a481010ff215342a1837908ba25f44d2802f016e2752067c6730ce215342a4801500260de45328f7512f9019633986710f5a033c003806500c62a9c46940cf8ce619c4067897d0a9a0c3c188803d014e1f5c3bd86730ce20c442a485430a760c2c1828101029a1fe40578119005e115c23a89b713de269420689ac8ef7032433986710cea26fc4be85690cee3da40568a8f10b6256c2a98582819f00f433986710f5a15342a48379002a1dec00380c70ff219c4339854d061e0c4401e80a70fae0134064820b07ea19d44df848d0a920de400a852b04c2226c01688c10a761dec1bf855d019e3da40568ef110b6182c0ca83db00fd1dee01e85490a9a0de400a8a530a5719cc33887ad062215242a1830b060a02cc080814d0ff2001c0578f230482097e4d280b9124100f633986710cea26fc0648025007a15a42b5897d11820824020803f0ff21f5c0b88261091a0fd412f809f0d261d7c35380f280eb02cc339867106160c1442f80b7016a26944908329048e061c03a425f8ce219cc0648675137e00f42b588c1035e013406486710ce619d44df803d0ad225f42b588c1007e1f5c02087f9007215342a4856706ee017c12f852b11ee1d760748f4701d514ae33986710f5a0ca44c2805110be033c003425f8ce619c4185830514d2091c52c8921045e297202fc6730ce20c442a1830b060a02cc0a8824700bb217c05a8920807b19cc3388675137e281c45d8a0704122a3c1ba852b0ce219cc01e87d702e6009402e874b04be1d743af877b0d5219d44df866700be230402081bd0ff2123407a86170166299212fc0c90cce172a02fc19f0cee19d42ad858480bb19c43398a07151e08240128675137e1b3c0dd88c104be069a01eca07151e0dd410480250ce619c433a89bf062215341878037014a00fc01e804d11821fe412f8171091a017c55189a5154e234c02e885f016e279c07a82a10d5224843a588f70d9e05f40d44aa78ce619dc0e885b2954719c433987ad0a92150c22e8ed108a5017e33986710cea26fc246804d0f5a15242a1806100be001c469885f054a279c4d2845d015a114a4f3c0b709be1a1a295c0250ce619c433a89bf01920c442a685490a860c3c295852907ea0fb43eb8985014a00fc01e806100be013446087f911a6217c12f82a50d0e02dc4f34209819219cc33882090416230401f87d6937b19cc33885490a860c7421f89bc94cb19cc3388675137e15242a1830b060a091c22e89210bba2692503c6d1151d1a5634a874b0ec2035a4f3c0b3137b11744d2407f8ce619c44cb80c911ea170403f49bb93ce024c50b407f8ce619c44cb88f500fe291a4cfc74b0d2925de10583f50135258e33380d70fad24e633a89388eb71d6c06b495b8cea19c430248ad8ce619c418582fd115924e633b8582923b24e446048d18622152418580fd0ff122ee12f8261118201043fc48ad84aa22b2459c93b0c162062456c8191275217606486730ce215342a4830f061606fc1bf88c1006300c44be485b8ce619c433a89bf0a9214ec18582fd08ee09544d680d50bda2a6a423c1fb011d20667ab8a9a8fef02ac77e47d582e2098424680f11ef2185a35cc74b0d71045608a885b108e042c40c4115822a221c083895a8f0b1e143ea827d04fe2b623eacaf704f22c3a3d5c6730ce219223c4c6730ce2150c29d84d1099a1754323478595462abc13d8aa68e6f0c2c07e80448cab1e142e542a3819219d433889630ad622b208ac109020a226206fc3170ab103461b3804481930c140648543062219c433b80d110ba054406f800b0ca9037e06f80c914461cdc33886770a9a0c3c18880c901521f5406f8543060a034442e814f02a21eac2a489f90126292c15187f7005e25dc3c4801907720de41ea8393022a022a3c4c6710cee0324068885d0cab3d1c32a47378ce219dc2a6830f0622032405487d501be150c18280d110ba3d1c0a887ab13f21cdc45d802d0f111cde338867701be1cdc459897681bf0c140648543062219c433b80d110ba054433989bd0cea26ec2ec85db01bd22ce33886770a9a0c3c18880c901521f542a1830501a221747a381510f5627e401787899ed61fda39bc6710cee153418880c9060a150c068885d02a23d1c3d58549000e00641c085791e751ba612a819a827312140b78261016e03d445081388d6b002c003468183de16ba32ac7ab000d08de33b86730b65034633986710cee26f427287370d020344333867513761e243d388f71239034633986770ac616b433b86710ce626f433a89bb05521cdc340878909ca199c32a85d9133e1e9c48e82370d6a00343d585490a860ca4068845c846f1cdc34087890ce619c433b89bd0552139433a89bb0cce08dc78a899e84b7159419b42378ce219dc11b825b123a02d43fb8311061602cc2a480fc84b708dc0598f4c846f))) (q (q (ReplayFast.packedGroup 6 0x6c02e800680f71e243d5405d8ce619c43d683110a92150c185830500ba1fdc05780fd0eda090422b825f0ff101761858031067619cc33883110a9214ec18282fd00ba02cc0b280ff113a1fe40b68507068629c453e808f03f60a3c03d8a7880bb19cc33883110a92150c185830502021db40a6824100ba1fe203fcaeb051e01ee13c8964807b19cc3388675137e0324187830b037e23042b586ac806319cc3388675137e0324187830b007a00c403d807f01b229142b4856b12fa2304070c367037d036633b867506ca26c203fc07b007a19cc3388675137e0c442a6830f01c2033c032807f0fae029c1b786d080ff01ec4e280c90cce159c24480d900fe013434a897681b310cc018807b146a28e45258a650ce619c4005801101b203744e98a010ff2217c017802d009e1c664938324891301ec52580310ce619c433a89bf06160c144d285dd047e2482070c07b1472292c33986710a92150c0708a4080ff19cc338807b149600c4532803d0f5a19dc33a83110a92150c185855b0b060dbc00380ad11ee03fc229875c80f700f41888549061601fc38c836f01fe00f403f871906ca00c42a4854306160c1403d8453047e1ce203dc6730ce21fe433886730a9a0c3c188803d00fe1c641b780a70fae14ec17e8169113a01ec03e88f5132e0d0c244881913b224ec016819511811ce6338867312421fe4018803d00fe1c641b783650e6e02cc2b38675137e199c4d285dd0fa91cde3398671062215242a1830b060a091c0808a6508ba24843fc8a690172269238cc07f006200f433986710cea26fc06483110a760c3c18582fd151e15ac46081bf007e1f5c0b4889d00f601f447a8997032a0d0c45946ad96aa2b1c339867106160c1411f8b05045e2482328c1ef077216ca03fc6710ce6032433a89bf12fa15a45034065949629143078a4c806301fc33886730a9a0c3c1888065014e1f5c0b98031016600f419d85490a760c2c17e80ff02d21fe444e802f12fa141c1a1899700fa28c2283c6730ce219d44df848d04c226b42838a9701e21a843cb873908ce183c4818a8e80ff019433986710cea26fc1888549061603fc3fc848d04c201fa244c5d312b503862298435134901fe33886730a9a0c3c1888065014e1f5c0b9803101660bf407a86a90e961d8407085671eb2159403f807503fd01fe33886730a9a0c3c18880a70fae14ec03f8ef307bd038606486710ce61534187831100ca029c4b140658ce619c433a89bf019201942b581af118101d62b186ac80cb00f4032836f151d0196018801702fa19cc3388675137e03244be85690f9601940d7804680cb0194339867112fa00c400b87ad0622153418780a5091201d42b2801704b60cd403080e1032501d606486730ce219d44df85690a92150c58c845300ea2692244c6730ce200c400b87ad1da101d606486730ce219d44df85690f5a10d47688b4680cb19dc33a8650806305f401e86730ce219d44df87ad01920c442a6830f06160c1401887d7014e0294006807512fa15a43e580650aca0cd403080918482064a03ac6730ce219d44df80c906ce0dbc01f8065118215ac5aa4031807a19cc3388675137e032418885490a860c14018807502a2217c048836706de117403289a516aa29a451180bb0ad6013c49088c1030e234a048c3110062003404885490e6d01d601280c907ea082c0b9803d067619cc3388675137e013404f86970d261c143af87190d4e01d44be856909120d7203ac025007a19cc3388675137e03242a4854306ce0dbc22e89a5090a01945aa856b118201043fc826101e5019633986710cea26fc2a4854308ba2694185830510b900c601e86730ce219d44df85490a860c2c1828031009a004c032897d00ea29a43b6836508ba22ee4d2885d8bba1dee12089208edb29a433986710cea26fc2a4854306160c143b68241124217744d28457019f174c75f40758ce619c4026806512fa0c44185854902021fe4048803d0cea26fc06485430a56217c05b89a508ba0d9403a891c80cb19c433983110616152408087f90cea26fc064802f117627e44de89d4806319c433983110616152408087f902fa03242a1830502a2033c42f80b7016a2694490845d0aca0194027805111a626140c3832911823d4c0184065863a19cc3388675137e032418582fd139e22ec016897d11820ca47878236807b19cc33883110a9a1524187830b007a029c3eb80650ef604043fc80cf13e2017a3bdc6770ce219cc2a6830f062200f405387d7145a2174501855d0cea161429d83e100fe06543bd8f690c1622b23bdc6710ce61dec3d68006945b153401e854913e327c4481837e93e3019433886730a9a0c3c188803d014e1f5c33a89bf019225f42b48a2d148a27c40498a1e945b280c2b28938940719c4339854d061e0c4401e80a70fae1d6633b86750a920de4501897d0ca21d623bdc6710ce615341878311007a029c3eb877b0032005c501cf6d10b91dee03286710ce615341878311007a029c3eb85490a860c2c182810102a21fe442f877b0036017c067ca0313aa024c51640658ce619c4188853b05fa01940b4889c80cb01942a6830f062200f405386730ce21eb42a485430616033c0088a5914a6001c1bc80ad12fa03fc229875901d6240c47b4a598ce619c42a6830f062200f405387d70a76) (ReplayFast.packedGroup 6 0x35433a86710eb122ee0f481cc877b1f2c1de8a3c91730c6c2a6853b072622de7b983e091673dcc456485b8b1a2a4a3adc6710a9a15244c683c7148a1d6c1bb885b1de51db639c876c9163008c526476d8a9a14ec1ec876d077a2a1a456c023148d22760fd819c8c5f15b4317485f8b1a164c59f4695851a08de3398671046d1a4e34986970ce619c434a485d8ce619c426485d10c8905fe117817e90b715342a4832b06ed20665718aeb06a22b7206ac6750ce220644ca80d4903317a42f7892c8ff3183c2fa4393898a0e4a3fbc6730ce21f5e26186448eb31d644c6475d8cea1d7431747cb8fae1f2c59747d787860f1c59447d58a76153403b83e116ba2cbc59f87d5077e1db23eacb2f08ca2d223e5c3bf167d1eb633a8671019226d42b588b68efb150c29d84d1015e132a352c6a50d2e19cc06a86a50c4e24ca3bdc6770ce603244d7862712a91dde24f84148a0f19dc33885068edb19cc338898b131a18944c3475d8ad6250239cca830e722a6a3adc6750ce203244d5856912dd1d6649585eb13111ce62328a8a8e6f1ab433b86750d52189c317895d0ade24fa354c6770cea19cc35446ad8cea19c406488b10d5a15b44bd46bb8c5618c401846ad8cea19c445888be8d5326e445c856f12e91a9633980d51246189449246978c6618b401846958d26264c31389908d2719cc3388949129a18944a54681918a16f446145c786a20c8a2e0c5c70b820322333c1af13e914ae1da85ac8a0f237c4b585bf12d112b62a1854908ba0c2c18282470cea297c59e8b43162a2b045a08235087e183c487448582de02dc12e80f4883f00bc101804f1135101e06e82b902a1085e10b80a481d303dc074437d8812087c053437b86f6151c1be433787ee3ca2197c3ff09d2154212fc40701490826339826d0c3505460bb815082730aa432940eb8d761a82073c0eb0002039a080c561066903fe248851307f2154205cc17300a2138c09e405f82de0a94027813c808308bc11a8d2a807b098424685331ede03c2018c6710ce6017c3fc84ad0ce219cc02f87f9006200f402087ad062214ec17e800b000e02ac0b281fb033200ec044405f806200f401280770ce619c433a89bf0f5a0324333817104c2123402f80f50d521a943a587790efa1a44080800b000e02b442d85e70c2a15a42b5897d1182082401f87d707ea027202fc0b3027100f633886730a9a0c3c18880b901521f5c0b9803d0cea26fc3338549061603fc3fc8261091a3d642b3825f0ef21ddc352861700be25f401789e301ea02cc4de405f8ce219cc188830b0a9203fc3fc825f0ef21a942a6830f017202a43eb803d1eb219d44df848d04c205cc33b832f11821614016855f00be03d2197c6710ce615341878311017202a43eb803d0616152407f87f91eb20de401880410af2153418783110152150c0fd808d07aa0ee479d425f8ce219cc2a6830f062202e405487d7007a3d642b380c90cce1d6a05cc03d0ce619c433a89bf0f5a199c188854d0a920c2c05c81390166001c05680ff0ff205c4130848d10b6179c197897d0702159c12f432f8ce619c433a89bf091a09840b880c90cce15a412fc6150efa1d2c35480f08083010409c80b90ce619c43d6830505fa3dec12f800682730c2c18286710ce6152401e854308ba269433a89bf10ba2a5a05cc03d0012004c0088736808300f43398671061e0c1402080b9001a002c0f78a6511a62b3c51181d515dd02e602080250ce619c43d6830505fa001c7a3885f017204e412fc0ad051e25943c2885b046f17443234139807a19cc33885490a8611744d28101016e2342080c6730ce2152401e854308ba269433a89bf06160c1442e8a68817300f433986710cea26fc18885490a860c2c1828103015603f422e82410ff2269449084df054204e2020c6730cee0c3c1828041046e24d40f740418a9a0c3c01e80310ce619c43d686770a92150c18283b900820f541a283810ab6240c34040418ce219cc2a6830f062202a43eb8759007b00f433986710cea26fc188854d0a92150c187830b060a003c00a801b0032054405482470202217c3eb89210ff202d453489d50bba00bc4d2832f12f900f633986710f5a001c01e80d90aba19cc33886770cea0c1417e8041015a02ac7b4885b12b6182c2c285d1032a0a4c4b281cf0f09010602086730ce219d44df830b060a29a405c88ba808300f433986710622152418580b300820dd408087f90172269405b852b10bd02e62a4854308ae107c20d895b1159010601e855d127100f601880770ce619c433a89bf019215342a4830b060a00f412f89a5090a2a3c2b4856b12fa23041bf803f0082009410487d70ff205cc1fa809d04c21a4c3af86a701ea02cc05c877a84bf2a3c01e803100ee19cc3388675137e1eb4064854d0a92150c2b4856b12fa23041bf8329065e00fc01282090082261400387d70ff20fb40b98261091a027434b86930e0a1d7c3a686a701ea02cc22b841b083a26b44db84d51e7101762b08336807b032433986710cea26fc01e897d0ad21eb42a485430d5a006c2b2825b000e01743fb893080bb032433986710cea26fc4be856900621eb4185830505fa017412f829303f61564244cf2f0339097e02e803100ff07ec0e7405d95562c143398671060a0bf403f403d8ce619c43d68367007a)) (q (ReplayFast.packedGroup 6 0x50c2a848d388721042468c361068923161b283448df3003c37c46bf8d7e0bca461c365068d2306249861a917f08bc11241418282007245cc02117d522de12488b3833e066a458c60f0bc5229e0ce819902be0a2e1328254850f0a1c145485b84620892201c403014d0a2e1458312847708ec0c948478c72156215ec4f9057a0542411c1ab0331206604980588faf06940c047d5849206723d3c199033e06023cbc19f03311e2e116876e8f0710e41188f608f0310dc3ab4779845e1dbe76582248ecf007c5ca4765886a10423afc34b06891d5e77584108eab12a420a474f906e1d023a6c16f1e35107e1f9841e80bb0c5402e403d82e200f2240c66b0901121e24389e68e9705bc453473f806a2062242c487090903a600580e8827319ac09c47178cda1e9a382c6751045197e33a8f108c2f19b430b46158cda185209dc16f027504f60b7813c8cbb19a432e41738cd2197a04fc173013d026e0b9809a8b9719bc2e540f582e203d2078c17101e103be0b880ee81e705c407946538cd6194a2e4c66f0b911bce38286f28db71c1436d46f78e961c5a35fc74b0d7d1b9e37b86e68d3f1bdc34f46b38e7e1aca34ec73f0d391a3e39f868e8e531d7c39447218ebe1c8238ac7790e291cf63c5873c8e3f1e2c38f473b8f2e1cea3a3c7570ecd1ac63ab86b08d371d5c34d468b8ede1a2a167c783059d1d163c1874e8e871e043b245998eaa1662299c74d0a651d063a385328e031d1429946ff8e8614ca37ac7410a650bce38082f2880f1bfc17942cf8dea0b3a0b6c3151d81056e0b6815a82b305b40ac409d82e602720aec16d02b9018e0318406866f144419b421782f6085a12fc17b04bd1f4e00a8a5284b7006c12d4101862a04023e5c17312ed035e33780d68edb0c547b14703862a3caa37ec4951e650ffe1ff8f2c83c3004c0f046f9862a3c4a371c26b1e1508e600b8238815305ec05440a782f6029a0a6c17702990cd618a8334814b05ec052414b82ee052a0a4c1770291053e0bb814e871f0c641c7416982ea05a20b2c17502c9173e33b85ce86670c541994339862a0ce2216c31b085910ae18d842a88530c6c2144331862a0cc21a3c317068d0d1618b8344885f0c6c2174431863610c207ec17901f90e3618c838c87230c641c8461f8cea187a332c6710cc9187633a861c8c3719d430d416382ea058a0b3c17502cd198e33886628cc319c433046598ce619621bec17b06f91b2e2768f348d270ae478c4557806a2b8a1f1c1a705e61bf43bc86ca87bb0bcc2998f1f0e050ef637c82f286230bcc382870281ab0284037406587c614e41ee403581aa00d403285d306363c2206ac065063600d406a81898baa3c2206ac0350cee19cc33883110a9a14ec1878f7307c2035451d8b2f166a2ccc32d855b12fe047c05385ad1de60ed43e589bb0fa5035601a80d500ca0c6c29d854d0aad047e4bf8f4881ab0c2c17e82550a7615347b983e10a9211ec08f83bd01aa16345b1411f8a7615341f08b5b148e1f2c06a411d8832091a032c6750ce2152429d80650fae00d42a6853b023e0c643b6811f0632019401a807f023a190c784411f90b622fc18c853b0a9a047c1f086e30069047e45f831900ca00d42a4853b08e6150c0fd889d00fe06640e5824904e6067c0dd81d1023a127c32185590aba15e44598453118a119476c89e116122be421a835312d9047618c81890721019601a854d0a76047403283e106321b8a032c065023a28ec5958afd166a19d4339854d0a8614ec1ec8b290996129c3e58693131e26441398ee51661047608e80350a9a14ec08f83190aaf3dcc3b6411f80ca2cd45978b330cb6152429d8473165619c42a18b290996129c39c89a680cb019408f811d806a19dc33a86710a9a152429d830505fa07ec03f8199052606ec23a86050aa6155c2c18f49023a3bcc1ec411d83f60664423808d023a3b0449740659ee6019401a83190a7615343b6c3e10dc5019646080650a8614ec265854908e61db2371c38f031319dc33a854d0a92156c1d48f650b0501962a1853b099615242398b5b0faa291a01ac6730ce200d459780650312175432284c30dc522b613981d10399019633a86710a9214ec0c487d7006a019429d854d07c22cbc2a48b3308e6230c2e1c5c30b72032242dcb2f0dc7163c5944189806a2cbc2c68b3480cb00d40fd8199033e22741248afd00fe072c13981d104521b8c3ab86c500ea060455e403590b6019433885d30ce60c442a6853b05fa00d411b8645051a130c0b283d9108e047a01ac06510b6174c01a811f804628c201ac31b0ab215242a1830f06160c1417e81fb00fe072c0cc8293031202bc0df8007006a003c005808908ba047c217485b80ca19d433885490a761d6c3ebc5d11d711d6e54987598b1a2a7a032c6730ce21d64032875b0baa1f5a3adc0650eb2216c18282fd11720a4c0e781fb118101963ac8319116e0e3c7b988ad0a9214ec23986770cea22c41e38a41149a11943ad85bd00ca26a2458c8b71ee614ec2a48473118622c2462cb03169a08a437187570d8a01d40bf8ac4916f14ec2a688b691672c2c5a782290dca1cfc5af8eda8eb315342a4853b07b222cc7b983bd0eb211ec461c30b05fa095406a48c18046293a45fc8b30a9a14ec1ec854908e63dcc1de8f4501aa1d662c78b4281ab) (ReplayFast.packedGroup 6 0x150c29d830b060a0bf414982550c8a033c26641f383d2072a090c121000d0236761866680c3158c2ac40318cee19cc2a985ad06ea00c41d48ec3023e00c406c85530ce619dc0cc819d0b5e0c3c18581e3037e0d9c3ea403186ea0184018858f162900c608f8199033e06741248355006201841ba86770ce6154c2d781d10b5a15342a485430a760ec4046898f03e62b740f18abb039e060413986c515f23b141178222881b163c42f8b4486ab154c33986770b5a01842068b1c80630d542a986730cee16b4018840d87522d042c7837486ab00c408f8199033a19dc33985530b5e16b433a8f5b0c061b8c1a3832906aa23c446c85dd11cd0d561aa852b11c90d562ec840c8063047c0ce8249033201841ba86770ce6154c2d781d10b5a19d42a4854300622c741aa8b1f0cb6122459088f10baa114c37188e5081b177c46b4355963a19cc2a48543019e17443018b1708a62c8457c83490d020e2c1aa862511d210344734489963a183c58c890315f21de455d40318332018433b86730aa616bc33a867111e600c437184891639206614681ce8d032c5c2a1853b162a132c25383548b8310d421f8a628913176c46d40618aa619cc33b85ad00c20ec418e85af03a20e5408f8317060a0bf40cc819f011a122446381e3039e0674139829304921e2c1a3834b0d02170440c80cf16061de45624819833e0d2c2eb80af1e9e0c8c38587110d163be40c08a0b146a20644ed48c78a9a1524187830503de06bc481819d07021f561a3878b8c063d12244c30b05fa1222340c929159d170621a831f0e223be4373818104522ada046c3d5011a24bc1a245bf845e183c21a890e8aaf2394473852b8bb62352283c4771ebd018608f831d0aa619cc33b85ad0a9a150c1dc85af00c207ac1ba81d10a763d6c28383df0a560d22283c3170a760bf404481651ef6141c295c6030339141e33a86710c1609242c78aff15821e2c52f4375823e154c33986770b5a0dd459f89a516361f545838395033a141c5ad80cf0ba22d245ae8b5906ff10d41bf450786160bf47be437f864e1c4438686e70e5e08a434b841286eb3d6c2e8859316b90d5633a86730ce223bc47588ed037b189c772411f8d020d542ad86770cea160c2e0854d0a760f6401a830f060a047c0de8375120607bc1bf85070aae2af40ea8a168a0f141c01089cf03aa276a283c02113bd06f633a86770ab616142c180350a9a15241bc81bd0ca1047e33b83550ab619cc295811e86ff19dc33885be86ab17042a6853b07b200d433b8673061e0c144638561119e2cfc47185af03de25bc5948b3d0a9a15244f5837f06aa141a471c8c70ac219dc339852a919f163c01a859715d9233618282fd0521231e34085490a9a0ddc29d85c107b2141c2c8873e8e132cd4590835116ad199e3338aec8d0300d457685c10ccf165c59f46518cee19cc2a68543061e0c1432845c1806a19dc339830f060a26944ca87090cce158c47081ef0b660e542e0879711c517061828035061e07bc2a4854d06ee19dc33885070e7e170446681d50b7f16fc34088c6919b0c3c185830505fa2b1c55c835115791706187830b060a0bf450f8a1706a228422dfc5c10cee19c446685bf119d238e01a8aed16362cbc5a98acb144207541a8892891c30ec41c745078cee19c428385c111c216f44714995934a00d433b86750ce615342a4830f060a156c2c185af0b5a16141bc83b1037a07ba384c53b0a9a0f841dd89a5006a19dc33986710a920c3c182899706ee06640cf86670aa6158c4d4899503de16cc1c58645134e1c242c68b568e131c244d5499586320ec44ca470986a219d433883230e121c4c3a283410aee117c30289ad0c1e26be2c88aee935b164457849a98cea19c458d8b2f16a62d641a883230e121c4c3a283410aee117c307860516b5199e0cc80350cee19cc18783050b5e16b41d881ef13522cbc0108666935300d44d449ab8b222b724d4c59114f1269e2c88556934b158477949978a7615341f08319006a19dc3398549061e0c141ca85b30b5a158c2b081ef06ee06644cac30f061606fc00480a1008a01b40038089018e2ab2089cb55062e05f433b8673072a16cc2a4830f06160c140cf81a513f206640898995010a07ec0f78009000e01b402180c701f926560cc819b049219dc33983950b6607442a6830f05fa16b40ff855303d2085c4ca800b14d21e2c58449958cea19c418582fd008e0d0c30282549327165c5774113833e066418b86770ce60e542d9830f05fa0d14089838f1682264c51181e903fd044e1ca8113071e2d02089c549063a15341c083950a760bf44c98a231e820284036808b000e044c0b24993872a0e6458e85611e7526460dc819a931f28dc51c8550931b175426380af085d15ce3078572931706c44a0819b0322098c4c4c2d904a9261e5478a8d0625261622086fa92ff09240cd497d8362066a4bbc021178925d626380af123925be0d7819892d70c6c79f49698566083418949659436286418949638c1e15da4aec4350bc9256e30785e0929b007c5b4494b87f60d124a0c1b1033124ee24f84129273117c2084933882224c61a5892d88be0d1a37cc3750df124ae134861a924f0d9c1a34925924210ba25ec4b3097a1542490c001067124762ea843091ef00845c348f5803e31a246fc12502ee)))) (q (q (ReplayFast.packedGroup 6 0x15342a1853b06aa070c1dc84cd051a22ea195c037150d0a8e4bf8224807f165401f408d8aae0a8a01fc37f0ace15342a4808d006a00fc790832b070200e418582fd0dd10cae2b0832d1e750a8e15186970f5900fe046837f0c42159c01b80310cee19cc2a685490a860c2c17e80010b7607242d985af06560e041dc85bf00d600fc37445bf800200d418b830505fa3cdc14945bb806e18843be86288aaf19dc33a86730aae1a5c312895f12c215ac45545578ce61dec2ab856b116a189c45245578cea19cc4d9862712ad023601b808c86ff177401b86750ce619c42c9837f168514ae33b86730ac61cd2239c0370cee19cc2a68543077224d432841658ac200c433b867308e616bc0e4816488e7158418b8621006e00c433b86730a8614ec2ac85af039211cc2658421068d044e33b867306460e5408985c50b65059634b86730ce20592239c6730ce224f44b9862712e11036567807515dd05964a28625128502362c98ae4806f19d433986710a9a15244d2808d006e00d44ca8377081a0594310852b0b2a2bac578837f8c1e25e4311897a82cb00dc01a816506fe155a0b2c5bb081a00dc2a4854d134a26541bb85430a76114c23981650e7225b20b2c037011a059401a84350cf516ee4d28037132a059439f859116a60d44597452b8e7e1654384440d806e00d4206858d0b2a2bb2206c037006a155c18282fd046e21741474165934a00dc01a840c806f269401b8b1b02ca01d44d54165934a00dc58d81650b1a2c82207c60f0be10dfe2ea87f682cb02344d2803715762c6c33b867106160c142c885c315ba0d540e1838b047e2be411789070b6e242a01bc08d0c06158c01b85bb02ca0d141a4838f11520d2c22f83950b52127c19181cd0e221c3413986e70e5e103c2958ac482cb150c4d28549011a16ec22986030ac600dc018837f03a216a40e483550722127c340843509121b1c0b28185045e254435d8b0e86ff150c4d28549011a16ec22986030ac600dc2a9855b0cee19cc2d983950716070c33a86710b7e181c124875916922d741bf8b068b7f0c2c182823f0cea05943ad858d16a62d245ad85bf160d1d6e33a8b5116ae2d8c2df8b0e8d032d242c68b508b77180c2a987f70eb505962dd8aca806f180c2ad808d0062269418c854d0a9214ec18782fd03fe0f541a28349071e22a41a5838108be0e5424f83230e1a1cbc207867b0726108c0b28007006e022a33dcb490b222b9a301c031134a0c642a685490a760c3c17e867b0d0201d403081ff07aa240c1a28349070206bc0cd860308ed1a06046867b152619dc33985af0b5a0ec41ca830f060a07bc2c6868106460c9c1a58435068a2d441c581c28d031a0404686730cee16b42d781d1152619ec18283b1061e07bc2c687110e1a3be43978185045e2c3c58184351276070a340c08d0ce619dc2d683950b5e2a4c33d830507620c3c0f7858d06160bf45628ad3086a070c193838b0e1a0d2439789388cf72a4c18c85590baa1d62333c349084222a22efc411045e3b5a046c08d0bbb16345ac45c583a206022abcaf70b222d7208fc3190ab102365b0808d006a070c1aa838b068a0d2c08f4355806219dc33986710b6616b40e485530c8d070e01886770ce619c432287ab0aa63bea08fc035134a2c741c788a906920e5424f84c308be0c8c5a6867b0e1900c61aa8031011b26bc5ac403186aa02344d28031023e19d43388557038610342ee8aed16b61e5c06786051692117c21a84110e563b2438385c5030117760e18355011a00c43398671060a16442c68af115ee1dd4323885d1e0917162ab811f011a26941aa81c3081a19dc339830f06160c1417e81d103aa16cc1ca83b1064e289421a80cf12c9070e1aa808d134a070c206c9ab1635070e2ab840d0ab60d5404689a50062047c2e28aed16a61e5c30786750ce619c42a485430b2a2d7432284c3093e2d24229843511ca12240e186c703011716206855b06aa02344d280310cea19cc33885490a8616442c68af715d61914261860f08a62b9c21a89a30b8a23922abc11f062e00c4030835515961644559440d8062037c08f4355811a2694018811f062e0c3c185830505fa01d42ac81cb0b520e44206835515722b3c2ab85bb8b1a2b522abc49f039e09cc2618ab7158a067424482490dca08a21aaca97023e023418b80310ab2072c2d4838f0722127c0e881cf04e6156c4d2835516321e5c0c086c30e8a1b042ab8347033a117c12487f9163e033c58b8ed915f1155e33a867106960d0c2bb86050c1e2c7a1aac11f011a0c5c0188559039616a41c881cf060a0bf41aa840d011a047c18b80310ab2072c2d48391134a15242a18453093e072c0e885dd086a122436381850456155c2e285bb0191155e33a86730aad17760e581d10bba1e9a244cee10e1e12222eec6c51d8a073c139852b9d8e2c0a207c435081d1036046811f062e00c42ac81cb0b520e4424f81d1039e01d44d28b1b15962d643cb81810d8e1c3c770840d1692122621a83251262103a206c30505fa0d5626184c505250236018811f062e19dc339854d0a86023403a85590ab615840f983b90b6607441aa8a21167e2c6c5658b5316b20e643cb81810d8e1c3c191832706b610fc21a89f514ce2d241bac00b1da10d5608f8031011a0d5440c840c86ab073c0ce86730ce2) (q (ReplayFast.packedGroup 6 0x13a4277842e8a9306e4128819a806300c44b445438062237a25ec03109790a1e0188286865f00c419740ff806203fa29dc03114250c4e0188f30852f00c42a8429580620c4a122c29505ea0a5a121c24505fe090a295c4650681141e2e78213095b07740e544738062072c0cc819d03ba099418941bd837a225a210c10710891036387876886ff1b9c113435593020c92196c5d50ab10cae426888b020a251a187c0af098e0492185c7fd10ce042443243058142011217ec28d039908de0cf857683871d143608577116e17d20dec959020a216206ac00901a90596254841282433c7438040e1886a0c9206ccec50449033e262839081931894443407b87560e3a03ac70f064900fe00c8334806f00340d78048806b003407040318cee19cc2a68543006200dc01f834b01b201ec59e832b037a2d1401a85ad0b5e07a40e483b902ca1ab409087370c4e18ba01ac07b006e06f45a280d9167a00fc33a86730ce215242a18561162a2d0401a8b3908a610d403a80c90ad2268431289a2819319dc33980c90c4a267203ac07b006e158458a8b41006a2ce421a85430a92114c0de853b0996036459e803f0cee19d44cd8569133100d61958035007e00dc03d80d9167a158458a835b13d601d418b80cf06ea12b20dec32b006a0c5c03a807b01b200dc33986710a9a150c29d835503860dfc0de86470ab20a342b084cd0772110c25641bd806e01ec19581c306fe2d0c57f80751582036459e803f0cea0c2c18285d5168208fc196860f045e059475b889e811b0c5477a407b80f61584467803f069600c41a3853b0cee19cc33885490b2e163c2c985af15da2d740e481c3046e191c210847680f71534467840d006e14ec1ef803103f6233c01f8037062e036403d8007011a19440048a8f0b2e2b741ad89de82430d2c33a86730d5215b42b488bc80f701ec046c52b08e501ee467803f06960d1c18580d9061e06f40df819b0f16000418b86730ce201ec04686450242191a046c30b01b20c3c0de81bf006e1df4466808c80f7233c7a280cf0162036401b85430a760c1417e80ad099a0a3c03d808d8b2e2bac0468af6837b00044678031007e0d2c1a3840d0a9a00dc29d83df010a0c5c06c85490a860c3c185830505fa011c0228195035e03f43288f7b015a133423b828f00f61e142cb8aeb037a2b5a206c75f007d03860d7818e81b300fc1a586d0807f19dc339830f060a00fc2b080e101b200d42d785ad076a2cb2190c235030508860ea8f3c807f00fc01b822106422cf42cb8aea86431fb41ca82211206156c33b86750b0a067c01b86730b5e074420683211252165c560440d962a165c56e432192522aca110c0370cee19cc2a6854301c2156c2d785ad022707a41dc40e1807e00dc59e858f16a500fe01b80310cee19d433986710a9a150c01f8221006a033c1bf81c3022622ec0708321077216b42a986050c0e117c0ca808d168a2d445908a29086a0e641918ee908210c861108113006e00fc1bf81c30ace05940468a9e82cb01d401a80370062153429d830f0616141c0df40e18442044c45d8037007e0dfc0e1803500ea159c2a68543061e0c2c19083b916c20594070808c864300c433b86750ce619c42d6855316c2170c3034113844200dc01f837f03860c1417e8293007e19c433a86770ce6088401881c90b5e154c302845f006e16cc2a685430ac20ee401a8395019e0c5c7bd811316062be458485c10ead044e01b803f044200d40678031039219c433a86770ce616bc2a9860508be181c12483170b6615342a1856107723dec2ab8567072a09cc1bf81c3038208a437286dd0e1e3b24190840d02262c72190c5bb162e170419045bb9db21e0c2538a6c8aaf2bfc5a08b390f06297a1bfc035019e150c29d84cb0d2a1332110c03f006e0dfc2ab822115ca08dc01b85951689088601f837f0aae08dc01885bb044206f42df85c3832a02320dec557046e19dc33a86730ce2181c2a985d30b5e16fc04686e3132606f42ca8ae6837b19d433984a7037a255c2ed8958844316ec01f837f0aae08dc33b86750ce619c47a585c30c0e154c2e985af0b7e09ec34b86a515ce08840de86e3011906f633a86730ce2245448b81bd1231170e018819506fe00fc2ab82370b7602342df45bb807e0dfc2ab82370ace00dc01886750ce619c42a685490a8614ec26587890636033c2e980610c0e06542ac856108e60ddc4b580090d5a16ec2e18af71566277c31381a5115d170e13d8a9e8b7719dc3ae893e8aaf00dc33a86730ce20c1417e827305220a3c2e886450c0a181c24f84c708be092476c855716710dfe01b830f06160c1417e8aff0b2e2b5a01fc03f06fe0caa283c36703f60f7c1a2437f8062102c0fd8035006e15342a4853b0a0d0cae195859714f100fe01f837f16c200fc1bf832b0b7616fe2cb8af68b7700fc1bf807515aa2d8c307830b060a2c3c11f822f0cea19dc48d8671123e00dc018854d0a7607ec5ae83df0b7a24221bfc32b0ace19d4187830b060a0dfc5a78b4d0c1e165c573803500ea0cb4562823f160608bc47f836713de06fc0d2889e8aaf165c573437f86560dfc2c78b5886ff175418d837f0baa19c43398647060a0bf432284c7051d0dfe33886730c8e09cc03083550ab20e542b0858f15962c6c58383230e221b9c763432d806e) (ReplayFast.packedGroup 6 0x1dc1e1826d87060f7c4a4413592c20bac17682a5026a0a8409882a9119623ec4ac85a112aa1d3c0bd87cd07ea05e43f7854b013e226c4cf848d0ec21f942e5856704d91d3e0bd87cd02f2009c3f7465584160fd432a466182ee05ec3df883f12c2080c10588210b42187232dc3f50e9e035a30ec17502ee21540828892806705d40bb89610a7a0bec33081150a960c2430e861502f605e42be857b0096255c32d802d00661f424abc17502ee20740828862924700b412e809f026a0c4232dc9fd13f6196c4f947e592c21f944ab41bd92c205d40bb81bc90e3152c18483030a8a02cc05b80b50482115c47c47e582ea05dc3f2483392c205d40bb892310e2041c419467d845e19f4208496182ea05dc0938a6e8387183c0e1495f8c9619344a8c5a5108d251632586490ba21c02379c6f30f2522661d8839081930324316862711310326064887e92871104329491b8d561a2448d48578a7a153c1ec8471166d03c642b83f504160f7417981331eee03c242bc20b10ad24fe105848d04c20aa449f885782ae0554179899f1eee215a49fc2a909ca0fd4105848d04c20f7429981530d121f2c097803c927705d443f8177059a0b1c08a85fd124524767bb899f0916247249cc54b02ea09742e08862926b152c1848799126319742f3861a8bf7152c18485fb0c3524be0ba8177057e0b1443989198bfa04523f8c25d040e00b417987f1133e246248fc54b125517f62a585fd1255247601783f3123703d448cc12f013d1fc601682070fe203d248bc17502ee042c084862d102d24560bd81750f82082c440489582ea05dc4418107108510860ba817708411f6e0ba817702f21f6c08387e290af1f2c09780f08fcb215c08288948d7f041427288968c2b05d40bb81790fca04143ef41218cda098424681210c29057612b86bf02b9242e0ba81770c66189c0de488582ea05dc312842188422212484c3ab002a01ec1c887a70a760cd2483c46511a5126e0dd819b00921624133849a9207130c2a8842909de23fe3f6829691e70d141a4834b08be1eb2478c8f11a2e10dc70d48f1886a10e468748ef83aa06023c2c8e70f0903160b8816f064a1e2c06248ed83f606620a7c4ed029d23ae034815084db09b430f48e987520e42473c34707f20d22472c5d10c99238e1c883f71151237e1d180ce91b70424113405780ae02fa46cc43511610e4e18c8392822f000408b807291af08b4456c185115a089a2fcc3f70baa15342ea891d0bf210ba467c43708252336238834884b70c5412d469b83aa3b4c0c2869b0d89231e2df8511072122f607b8042916b0d942ae8586915f000403648ab86960d441a28a14914715142a7853d0a96263c0268009070227441ad80ba914305ec0bc80090089227e0bd81750115221e2a5817b0a9e05e4021804b001e0dda433c17b02ea0f54045485d82f605d40bb800100da0e2c04547cf9d96089a3dcc35301751ebe56f835313b902ee2a5817b02ee15140bc885d140a004405d87b90f5e219c05b845d0f9d219e502801114a11fc64e38ed48fd30b9417387dd8b7604f205dca0500222944502885d10ce004c008817902ee1f742a585450fd202ec22e87f08fd30c241818179047a1fa2433ca050012009c4eb486580ea1b9242fc17b02f2067c016804b1399217600a8a0490b30d6c1a889e4908b0ec42d9863f07211df60db877d00951dee1fe877a81f706dc07d804a84d709ac131819a80571a7438780c100560c923d5c35b0c1e0c943d585768ffb004c0f581928dd70dbc1a2447d84c2123407986eb013911e623e853708f1147628e81688fef12ac20947ed892a123c1a347d58a6a15041ef47ad88223ba419247ab8e1e1d423d3c3d5071d1e5e202894b0b9d12461a2834909220e02109c2130c4610141a2478b8d3e1c4227cc4f9029900c60cd82d904c600c23c4c565032100de006877d0086097c01b478587020d1a3bec26703351cfe0fa81c90e7d076e0e681cf03be076c0fc829484d309a40cd473f8362072c0e6897d0ada07e4131873e8ef7084404280a48eeb0b6416881ce8ebf0b84380475d871e0cbe45483450692143c197475b83c6158c2da473f85560a5239cc1cd0396063c0c9873905561cfa3acc1cd03961cfe169820f0529054627b81508e73064c135818e880b10142e74735801a06bc39a473789de0a5a39ac18f05660642384c1df0399146628c86628e0314643324197836e065a371c35106491a5e34b807e8daf130c48e42ad839e0ab40e5432f89220cba368c2690c3d1aee0f386ad850a073208dc1e9117601c403782af023600440a646a9874e0d8c14b46a5839e1a5e0cc81cb05a2099410a4695839e08540e542d585aa05a210ac215055a0a52340c43f064919ee53989d70cef05ec0bc800d035e010a33ac17b02ea19ce0fd80888ce31ccc208465f9dd2104a328c291024518be2d785b1056e18a627a86588c470fec10985ce8c0f16bc200c4010b9d180e28b81628bf3123c2fac513052d17c6050800901aa177603682b902991716134892b0c3e17e478445c38bfe24aa2e0c2710cbd09fe272844111461b5c329813b04fe075a102c2050b9116fe1d4838e80af009c02b421f843e02a224dc49b01f915e62bc85588b772284078456d8abe06322abc3710b110dce07c83730089154626183908a9b))) (q (q (ReplayFast.packedGroup 6 0x14f417d807d10a21c0433185d112bd01f60bb8033037a082426e885302ea2584270832b0a3e20fc14f866b03b2204416181790fbe05ec3df816b00fa057441a85fd0fca098420386850e52027404d8025005e013442483ff0dfa0e0c19d83ca841306f410480b98c4214f417d817502ee25840de8033017220fa104c177006620fc14f866b02ea204416181790fbe25842a5830902d6194c3c387930f2a0c4412b8261106a1f942fe81150a1a24c20ecc177006620fc0ba8811058605e43ef817b0f7e25842a5816b0a5e14a41f783f5065618742d1859f037a0a9c0ec86530f260c4412e825704c2207441a87e50afa1b420ecc9610a7a05d40bb82fb0c4202e6313805f8cc60452019c96102ea017c30a81050172076401982e704ee24bc3f2848d041206f435f81390f1a271c079896100be04140ba817b0f86185405c81d900660b0443582bf04fe21ca104c96100be185408280b903b200cc49787e5091a05d40bb82c5022a0b0443582bf10e609d40bd87c3053a14f40b5854f041218741fa82a1061616ac445805109c609b43b0899f0e461d2404d839d078201dc1c183df111909b60bd81750f860fd42e5856b04d90a861fa804f03ae1b644cf809f04ff00b4136c19510c508260ba87a10a7a0bec2cd86631e1a19920ecc17b02ea258402f81050f8605dc337866b0c3a225c2cf85a1111601c402889c2817305ec0ba896100be04143e1853d02ee0bec101820b061618742d080b9027b198c33281358ba2192a05cc17b02ea258402f81050f86082c30e817704060c2c2d1888b00a216840de86490192289c45d8af304f22c32019c17512c2017c082829d0c2a05ac0bb83030a8a00cc2908483091a122c44887e5111217ec49c8115062224d43108659121500ce0ba896100be041430a81770172095c130825910e61f9443785fd022a03c40de86bf0c92242c09c87910f0e1e540198505112217fc48f403382f605d44b0805f020a1f0c0b5874907ea197430e85e7006503c62a583030a8a08244728658817305ec0ba896100be04143e1829d0c2a152c0b581770a9e101c37d82f30e4220dc7bb891d111203c43f880b9026a0f7435f84e30266137c19580f5111e167c01283290c3a0e042b38654826b258402f810502ea218c444854f061a04d42e4861d026f15fc2e741358a3e01dc0ba896100be04143d0817b0f8614f40bb854f05f60f2444683df07c20e0c1a188910a0a045433186650ba2192c4a8888b00a20e7205cc16b00be0a7437d80f106221e4c203868502f605d44b081050f8614f40bb82fb0172026c28f804f00a20c2c19585ab037a194c3108663019103c60bd817512c2017c08287c3053a05dc1f783f5065618742cf85a3037a0c2c027827e8173101c1ee8685026e026a02fc1790fde04f43f2848d0cda02e409a817b0f9a05d443f896102d6017c4aa820b07ea03c40a982c9058e11f446e8833005a0654452405f82ea21fc3d489610a7a05dc2a7830d05f6017c16681150b9e055e33186650ba23c2202fc1790fde04f43f2848d0172017c09a817b0f9a05ac2a7830d02ae159c2e741578cda120430b89590efe16841888203119504f605c805f026a05ec3e681790fde25842a5830902d624ec4e4861f0ace19544aa87050af62294025802d13ed02e60bc87ef04c21f9412b88330f52152c2e2405f82f21fbc3d4854b00be095c13088330b8a1f9202fc3030a8a04f44ac865902f21fbc3d4854b00be02cc05b894f08ba115c2b0832c80bf05ec3e680b91196080c09a81790fde25840b581570a5a149c246805f0fca1ae449d82f282af0c0c2a2813d12b219640bd87cd0172232c027820302f21fbc3d489610a9605d40bb854f083e24f40ab852909c6137c44d832b129e00940168329114a0e0422985d50af1055e0bd87cd02f21fbc05c88cb0b76017a09ec17b0f9a02e4465804f040605e43f784e502ae1f942468261027a02cc3f4874a827b055c3f285d9129e176c47d81790fde098409e817b0f9a02e4465804f040604d44b0854b06120c0c2a2824708ba05f419481d9127a247436c415782f61f3405c88cb04060a844aa866b026a05e43f789610a960c240b5861f12761c142bd88a5127a097448e82f2827b05ec3e680b91196080c1508955009e05e43f7854b061205dc4a38071027a1f9430f87050af6217c452413d82f61f341f780b91196013c101813502f21fbc0ba887f12c2152c18483030a8a176c2ec848d04c223ec4a7813d0166091c22e817d063a3c5a09ec4e50cd61d2c0ab874c817304d40bd87cd02f21fbc2a58309060604f40de84e501720bc4103820b114a255438285a30fca251c2ed848d00a223ec0c3824701661f7205cc13d037a13940bd87cd02ea21fc29e854f054225542d1894707de014405c86850e42026c1ce807700fa09b205cc17b0f9a04f40de82a112aa168c4a38051026a05e43f7830906061adc05c8a6b0166090447d42a189ca19ac09a817b0f9a05e43f7817510fe25842a5830902d605dc49f83f50fca187c49d856701ae1d843b18837133e0c444918257114a20cc2e085fd127a0454245850d0e8104f609a817b0f9a05e43f785a10b5625544a3805109c60a8435b813d01660bac05a88fa85d70c241818240854305ec3e683f5041614f42a786850e4220dc3e5839d0b92) (ReplayFast.packedGroup 6 0x5ec01387b680bf05ec0bb87b707ea082c130848d0a96151404e8691133e271c3b080f501ae02cc2b4845d065220e2027c17b02ee00cc4b0803d020e1edc012884107ea082c280807d0fb60984246866d02d614cc3448027026e0272012c1770066258401e81070a0201f43ed848d0cda14f40ba816b05f6026c027881b017214cc3a087490d121aac3908791004a207c04f883b0b3e04d402f8420804b026c0bd81770f6e1f6c130848d06120c0c18685a108421c5c4128187048e02cc07a8025005e06fc2bf8838813f05ec0bb87b70a96153c1018053013e0e7c012802f063a20e42bf8380826b026c0bb85a30b3e0a9c3298420817300cc4b0803d020e05dc027881b02f61edc1f988390afe02e2027c9610066041c04d817b02ee1edc280807d0fb60984246866d0a7a05d40b582fb009e0fbc41d859f084204d402fc6210c4a017a09ac10702ee05ec3db816b0fb6140404d804f07de20ec2cf84210b460a9c01680f18ca603be3c689c701e5026e0bb84d709aa10842cf883a809f00b410381370a661a2404e403d80fa258401987db04c212342a5817b02ea05dc2a287c1100a136404d8861005a03bc08a803d02a60fbc1fa88771102168c2cf830b0c920a940278a27090e1a1c1da868310f503be0ba809b10c205ec3e0807d0066258429e82fb01de0fbc1fa887711021994331859f026903be3ed817502f61f04016820702ee201426c879f04c21234336816b0606151448d87930ec614cc25281390842196431c80c911023c2405c40c98ad6035a04dc1750f3e05ec3e0896102ee153c186809b122a080c18585a310ee0fbc01e80ef0b9d026e019817502ee201426c817b0f8201f44b087db04c21234336816b0136045427f80c910ea03c40a9803d07de0fd41f48877110221e42d1859f0c460c2c2108869054a194c1658984807b2584019817502ee04540a984ff100a136403e87db091a19b40b583030a8a1d243c881390842196432685d510e200f20a9c3030a8a188432c888481e305d40bd87c102d6159c2bf80f0819300bc1f9891b0a65026e019817502ee201426c879f00fa25843ed8261091a19b404d80ef019103c632d888081df14f417d8156819305d43cf8177100a05ec3e0854f061a03242e78880819314f4184816b061a0bec1fa85331236199433180250ba201840df409b82ea1e7c4b080330a7a0bec25184a109fa13ec43c887d0cca198c42b86010136192a05cc54f061a173a03ec03312c2152c184817b02ea05ac0bb817900fa041c26c81090f821f8c44180c90b82187c38288750ace02e44408915091619bc06b8761123a1d2412b84ff123220ca064c03312c201f40838175021221844b0803300fa04240bc8175020e1f8c0bd87c1005a081c441879f0a960c240bb861b0c3e02e4077809f009e014418588770b563c2421085f70ba2032454e40ef82ea05ec3e083090a96187c05c856702f21f8c016820704ba1514348899f138e1c543b084850b9621ec440857b10ea122c1af86cd01e902e61fa83f3110215ec43a407d806625842a5830902f605dc05c861f00fa03c43ed87b701de054c1fa83f3108215ec41c415382f605dc3db881b005a081c0aa809c81df05ec0bb87b7103600b4103825d02ea2014184854b0c3e159c0b5830302a60574420866f01ae19543b087631eee14c407781a9016605f41198247104905760bd81790af6012c4eb415582f605dc3db881b005a081c12e8175100a1404184854b0c3e159c0b5854502f21a444cf8689138e1c543b085cb108215ec02588391382122c1af853301ea0c7426980b308ba20f2078c3090a9600cc30f856712c205ec0ba817702f2042c3d987d90ff60974103802d01e2204c2bd804b100e27cc0aa86cf034d05560bb817b02ea1ecc1f981790fb2122c29e854f133e1bdc04e835d00ee0cec1e383e1101503c60ba817902ee2584019810b0fb205ec3d9802d040e097406b87630a62069a03ec961006602e4184854b0c3e159c03e85c101e205ec0ba81770fb61edc40288411072082c1fa80d7005e1d844cf8079013903c6184854b0066187c2b3896102f605d40bb817902161ecc3ec8813100e082c1fa80d7091600bc3b0899f0dee0274011835c817305d40bb88950216205203ec54b061205dc03e8705108501f601989610a960c240ba817702161c1440a403392c2152c184817b02ee00cc41f87bf00fa081c105881d0c3a02e438287e4817300cc03e896102ee20fc0bd87bf0416187407882f102f21f7c24680f3006601f433081bd02ee05ec3df82031042258441f820b0c3a168c42684e105da1a8c22080b90ca504de0aa8f7101e503c60bb817b0f7e081c40e81790fbe153c186802f026e212204dc951072101f60bb817b00661efc0ba881100f201f418185450136188432c409b82ee00cc0bc87df02f61efc013854b061203c404d817702f600cc3df81d902f211f43ef40f182ee05ec01987bf03b202744cf81790fbe03c423e87e481e301f40bb8033107e05d440882c30f3a05ac0ae820905e60a6c14c8821105a169c07885f70ab108260bb8033107e1e744b081750cde19a44e5861d022a18e42cd855882bb05e40bb80330fbe095c12c8835105a17f4078409b8c361f9203ec07d0c9202e454e407d82ee05d44b081bd0412138419580330f3a)) (q (ReplayFast.packedGroup 6 0x128e782828f09430b4c0ce44878a6a14dc22e4485836e066a241cc830b2e31f223ecc730b1e31b21bbc71106490ba6185855b05d20e7c2a983b111c2226426184bb098a12c408d8377048a0e7c20b847c86ef0ddc2a383e08903107423ec8f918ce319413c8c6086ef226425884c5097623841d8831d08b211741bb800107fa17740374377863a0ddc14b88a111fa216452142e99932323c6278c9519160d4411883250e221c343738747044e1794174862b1922076464d4459885a1164218445b8c0621b20b4c2df02d1038e0bc817701c50e7e1cf8c5d045a32f222cc4e708b910862378a2f052d107e234836b068d03660c180d90d8910261708662880f04b403943c98246134208dc51102360ff41f0430b86160f242ad83cb06e70dcc66a43cb91c2337c1e785910b1a32941f48ce287930f241e583ff99b6163c67343cb8ab6292444c8ce70b2216346558ced02a607a445d863f07b90f26631855b07920fcc11783cb07eb1c44151cef90dce0a8a1f9ccb50b1e32ea1f7cc6d0b2e31921e4c3b111c222641e7849f08261cac1e4822f197616442c68c9d19820fa60f488bb0a0e21121eec3b1042616ca1e0c3c108250f2e1938325072a0d2c1a3834508be0f24395841087933b243a18183030a17940cf81d10c9e06641e3c6230b650f0665a84a918fd0e7e117823518a50c2e1858c6e86e7163c66f430b98c631d4185827784ee31b2185c3730ab62264667849f08261cac76487070e860c94659822f0616060a1b9c55b113231c424f835106bf197c192435d8e560cae76487070e86060c192830b8ade178a182c4a904f23b8a179c6c70dca0a8e0c1819f05450bc639587331d920bb637388d685d73244174c58f192d0b9e64b85910b1a322464d855b03d222ec0f981f50f2e2112172cc99086a324a171c55508850b36673843519bd0b2e234834685930d4c1924247893e091a163c4e709de0e4213bc5930b2e319463c88bb03d20bf41398c6104ee319a162c0ad18990b0e2aa8eba8583130c2a885f911510a9e273829685433b2436e8ec685330dbc1a3427f88b614fc22c4277845e12a477142758e8e1b12137c17902ee039c515426d84f23b1a12cc2271dc61b9424f870f048f3bdc1c841e583ca1ab2119c3af052d087e2678024841708bc13e84ab1dc5082662c843f19c100ce2aa838f006601c2103c38f11520e5424f8eec840710d421b8c5c83b3130c44c41bd893e06a61ca8390834f030c79e812d032b0744039412182e2048201bc1af006d061e4558a1c82e70054451416b86c21aa203ec3f700f905761d488c682af00641b9415583f206620a9c6a5033904f62ae8556827307d4411413780120c1209ac4e50271045615c88ea81fb158c3fe40f585c6147206bc4990b81032624985c28173102410f406389e6018a04fc35b0649027613780fc81370ff4052407d8a82151c1fc84570665017e26d839c80a713ac32c403d856218f432c403387fa029c75d80a4804b14f40ba817705f6258402f8115027a05d40bb896100be045401980250216042404d803d0946148c28f807d02f21f64130817b0f661e6c336816b013e18e44a885591012169c185807100a60e740e68725141a09d404e409f8606151432c409b860615143108659122d00f60ba817712c2017c08a807d00660094084817902161f64246817b0f6619b429e816b05f6026c17280d7007a205c32987910e920fa440589450cc500f603e866d12c200cc0128109021605d40bc81770fb2123404d82e500be045415f880305821ffc06b80b90db609d4174817b0f6605ac01e8741106e032440480f50616168404f881281eb014c0eb40c982ea05dc2cf80c91025035e0ba81770f360c0c2a284d709aa205c40489510cb103260bb817b02ea1ecc04fc0c9032a1fea04dc17502ee258402f811500fa00cc012810902f2042c3ec848d0f3619b429e82fb0136027c185829b0172135c26a88171012254433140b98f2605d40b581770a66194c01e8816813f05dc0bd81750f6605ac04f853307de0fd440485a31025027e0ba8177013d026e03e896100660094084817502f205dc08587d904c205ec3d9866d02d60274185809b013f135c26a88170b56202204dc96102ee05d40198025021605ac03e866d021205ec3d981790fb2098404e830b00be04543cd853d05f6026c40b85a7108e198a04ec29b04060c4204dc07d12c200cc012810902ea05e40bb810b0fb20984246817b0f6619b40b5829f0ca60c443c8820b04061d24409830b07de168c404405f80fa25840198025021205d40bc817702161f64130848d02f61ecc336816b0c6613fc162805f102e135c14f86530f221e4c3a4831107de0fd410188091026168c185405f804a0b1401984ff0c6601f44b0810902ea05e40bb810b0fb209840bd87b30cda152c0b5854f00be13542698809101a167c2d588130616082c14d86550622159c2b48799100e05cc32e83290b7a17a41bb880b0686203a02fc96100660094084810b007a0b1427f863300fa05d40bc81770fb21234336830902d60bec37a87950cba179c2f582551005013e01380f2807b05dc0bd81750f660fbc1fa88090b3e204a012c03312c200f408387db01362584019804f007a041c0bb84d51076134c41e817b0f6e0094420807d0fb601e402f409b82ee) (ReplayFast.packedGroup 6 0x127c25783910e7616943c381351221128637286c7094202ac25e81d511de06140cf822f1ab209e44bf8228897b128405586e5007612f413c8ec7183112f6179822f1841128625086c703aa061411784a5845a340a250c03b01fe2fda210c42109421c3c6c184a30ac235da251c3b70ab635fa250cd83045e0bca210c561084111f60378c748843108438780230ab6112c0378c75076e31a2225c06f18e11086132806f004631d204ec35101390fa619f8410879708bc1168d24878f10e476943c1820602c21dbc4350dc50ebe6bf835106ff0c9438780fe80eb01d41324247886e04dc1788711048e233a1afc4351a490bb621f82ec828f156c6f341178ab60ec4470889903d222ec0f981170a22188c0a38845099d0bb6118847c85cb00042ad83b111c207a445d81f30c4613e2132c22f02ad069e26488a8832b08b40c141578d8e1b94456414780020ebc1c884ed00e504de77c82ec823309e41bf40ff845a0bca06ac6e50d8e235a066c19d04ca066201dc5630676008c01d408584a20672037c67503f61a5c44e40699df21b9c456403b876203540378069019a008401d80ad0ac22f3a01dc38f0076021408c81f301fd04662b08bd0819b008418e855b06f6033405681a6819b23dc1c783910076090c04281f3019a03fe2c68591177a15445dc40cd97ce2fac5e280cd170210741178351087e23f206ac06901aa00842b08b8c81ab0e4424f80d506be10d408e40d586a60d442ad8b94819b156c5f440c7808a010c1a5819f125101be0668069083500ee000811900de01b415c803a80d300040ca80ad00d202841d88391071e035403680ff10ba14441e881d1018e051c14b81370086055c1a5819f03d20b941d9cea10b22393a172c17f05ca0e9675385911ca90b96172835d9c820bae2c88e8482ff388c2c88e0281ff0284056800107220e3c06a806d10ba0eec1e881d1018e051c18981370086055c1a5849901fe067c0f4817f1b8a16446be417f859a05fc173cdd50b22360a0bfc55305ca3624117817f0d861b143898ec50a56089412486091b4d0b9621a8718859b35b413bc5911abd033613b80cc832b065403480a1076204660008391023201b20cac069076202840008391032a17c215ac3530d01027621b8324808f027402341ed8f160c9a0d3c02117250656276806c82c3000411a81a6829b10d421b8d3c823b00845cc40e5886e081a06dc5611ac503362b08cc280d309dc2b08c688077053403484ed072100ce0b0822b04ee09ac06683cb02e6156c01982430022036c238823f032a0bd415a82b703da09540ce819b033e0bac08e843301ca00ec03883b3076e108208ec35513060d2c1ca83c70689036e0b9822b063a154c1a38349085a10c44738785069610cc22580db0a220a5c0bd8a330086067c1aa40cd8aaa0e9417282cd000200cc115855504860fa47bd80cd03da01cc1ca832713061c44386819f0dce1cbc0cd8249044a0f0465b403384d61554173803302390b9e44c83b100021b2c1f481ed00e50b96135835d05ce08ac2aa82431ef60b921aec35d1175120e3878ee108b724cc192437d85660fa2119c233052e0f3c1c740a786fa029c1b4858a88b322a41c7850f09d2133a172cc9305ca32446448c7b060a322a201c3d3046501ae035840300e5110e000836f009109de13b816082370ec408d88e0883700845b7441986b606941aa43f382ee05ec03543dd84d60a5213bc277079615541d2c419048500ce1d88301056a07b4019427787ba09da1aec2ab047d09de1ae8c6318de09dc63a435d8456156c44c849f074a323c6698ccd199e0d7420943a59132127c2ad83a518dd046e288811b0a820f821f4c26b047d0ace15982ab03990f2e0568242874b13741af416187e60582166c2cd074a0ffa166c55b11c20b341e783cb0ab616442c68cab07d233b21e5c43507950fce1f984d718ea10fc62643f387e602b41ee43f384060b1421f8c7487bb31d41d2c43518dd0be617c8307036a1ba2185c2d1052908ce1d2823285ff06741458198841306ec0cd4203840608220b0c5550616110c0b042e385a212820cac2f506020bfc12a81bf033505ce2a984fe82c30c2c17183dd07e60bac0b0855b02e61554003800902c2156c18e855308b211c42774161873e154c00080af0906065420d84a5048a058443684a306020abc039806b08b60ecc053846909030db41a3445b80e601ac41583b302f6041c25e890c883702bc240845a832b000418e841b068e0d2c19287111df21fb422e84f3030a0edc0ca445b91f210a4486810b08b505ce29f85470a6e05ca1f9c55b063a07a445d81f304261404175839f07e514062ad81f3042622ec0f48555000e002428285010a8e14dc1ef84908a0b15043ea84908a03154c22c846f0ab605cc22e83b3085e16cc174c63f05d10fce1398001015e13e41ca83270e221b9c11383f289f316cc03982b109f10f76171830b0ab60ec44708899019e15441e783d309620f74122817309020e7c17341738aaa154c0038173052e13fe23487ed085905ce0b98a4287bb07a445d81f307ba0ba6158865885c70c2c17182e889df31d46388c7716de137e0d287aa89bb0d4463844d78022135a26dc8a911c617d226bc555000d134e66b858f19c911f6432822685d30ba423e44d18d760a52252c1ed03d2))))) (q (q (q (ReplayFast.packedGroup 6 0x15ee2c78e6a8af3163c70444dd890603fa093c4c9072103e609381e506da03e426e82948adf38e42c88e768ad7396c2c88eb08aaf13fc299c22f054514c621a84ff0a5f08bc034452d8b223222294c2351da5149e3bd8523052913462688523800206dc45e41618762058228fc179060605dc184823f01cd14762c88e72880708bc282423388be127c1a3839106960e5418f41278806130425b823281eb03d4093450d84f23932201c8a908060e42282c4f905e50f561ea88670eb913fe399871108b5120e21b848289f31c3c77084f3864e06f4209409d992e2b2404e44dd836e012226cc72b033e19e216ec2dd0a310dae1b5846d068d115616388fe865f0b1c3f68454813b1e9c1ea832e8077027401d8d8d0b2e13fa26bccf50156352a25ecd8f015e352a252cd8f015a33d2251cd69015e351a23ec5610ac6385204ec47d013a00ec2b08d770b2e367223ec561013a1372225cd7d015a33ca220cdc3015a33fa210c0b30161088e67980ab1a91048645b8222813b0274090803b0ac6165c6b343e98e0e0eda1bfc56309e50d366e380ad1a05048604e803b02420d342cb837e875f370c0578d5486ff08b41bb8279094236f421f8ec706561b721bbcdb7015e354205ec16f02e202f21a6c121013a00ec2cb825c85db135c056852284bb33ec0568db682430274090822d086e09741a883250e220ad677c86e7030a0714113425d813a165c25e41218ab6027401d812104ba10d4117832b0dba3b1c2cb827901b509762cb8dbc824313e421a822f09420c14077ccff0156355206dccfb01563542050ccf1015a35a204ec0db013a03bc0508121026b158c6b7412186a210fc11883250e221c3434f86e70e8e030c0608225044e22c42f28593026a0afc12b80cb8f0e032c12741099b8e02bc6ac40ef8ac6156c6b580a18ab6027406d8529087e0ebc21f822d04ca04dc34e870f0ed6030c06082b5064a17942f1834f04c203cc35184410b2604d204ec03b0ac6359c04e835101b600ec0508e5b087e0dfa050c35105da01d621f8074813b027406d803b00020ddc225834d087e08c409b82650e221a7415a832501820d2c076855b1d522f74057804508423b4c0118c410142335a04ec0db086e042404e8351064a1c44386869f0dce1cbc3a384110b261184011802108fa08c406180c1044a257409a825701dd027606d84370ac6156c04e8121075e381a090c55b0ac6048412e409d8ab6158c06d84371c62027473442a99dc20bca04ec2f107d20272084c0db086e00ec2518351064a1c44386869f0dce1cbc3a388cf0ac6129411880c3044a089c4ae82a9057e18d408481350de60a02252ce5b013a38aa251c0db00760ddc2258121069b158c2524121846210dc09b82f1013a0354388876b120e233c208834d0d3a0c9c2f184fb09aa048406040db81b6128c06d80230a4e143226bccef020602bc29144a3815a147a06dc0db09ae33cc0558d491b06128c774816489af00ec6bd444b8ab6396206dc4d9089614a41db870d0e1e1cbc13281650046135c055856301b5135e2b184d68897008c2ad844a89f3156c6e744d98076158c25e84d9076e1c3c1328d6689b300ec6de44bd80761282252c55b1c4d12862ad8db88843156c6fb43778ab63aba0b2c43502c907b60f68ed285db00ec037802319b5036e01184d8813b10dc09b83768077027401d856301b502762b1809d0076358204ec563013a02b4057803b004610846788d471abe09e42ad8d6b06a20bb46b7409d807602742b18d68807700ec25084a5097a302c27c80af015a352c67a82350d3610fc28244f9813a363c25ec4a50942027401d822f09f202bc28e81d5030a1b1476284bd1d8d1476117851d180e09e476386dd0ac2156c6068c150a4310fc19544f9813a13e42b08d9e89f3129411784a1013a00ec60981d50ede061401086c70d8a1a743878ec50e8e3b1c13c827b0a4610fc06180c1064a179412b834f01de04d2252cd950942027427c81d51b8e02bc05684a5030a1b14762822704f2356227cc03b1831128627f85210a52008c29384f9004608bc21f855b09420ebc1a8806906ed14a6011847c8a4f02b4679806f0589147e28f8d7c8a4733f40558d528a4302746be809d0a3f008c0378c6e8a3b304c0568bf68a1b34840378c588a0b15846c444f98ac213746bb409d881602740118d930b2213e2280c4351b2913fe01184f99aea01bc63344a1889635fa23ec47d1b0502762b184a1013a13ba279c55b1ad513be2c88d6c89db08c4274c12f105505260a482af05730ae40e6425f8086097c02444dd80de008c63444d980de31ea26bc06f189d128604e85631abe008c210c06f18c50d7e21b835e84bb008c0378c94813b108404e80ab0ab61284387856104ba0754231822f030a1b147628227097b164413c8d5688c716446ea425d8076305460683b7183103c6117827903aa1f3a04ec55b0842128404e859103aa3b84387817d0486158413f80f1045a375421c84131192127c2d4839081e3375467f83b71a6902762ad842109423b84387869d007616542b0827f08c609e4010809d045e3b1c36e8ec90e8606140c181d3097a10e420880c101861794230825d026603c225ecbf9076e2ffa04ecc031896027461b446382fa090c01d838317ee08b460c84390822030c209846309b2) (q (ReplayFast.packedGroup 6 0xc20c8c36f093500d639a896f035e00d40cd8191041a0b641ee42dd884a1562018c94103620644018818e85af007c5c442598c12181416e834883b30b5c33240818206108203ac03b00ea02040ab8553000a33e40558d4f1b160d646bc82790ab601846d78d651b6610d4117825903b10d6601d80750102055c67c8d8b0156353c2a9800500c23594132cdb3086a099477084f902ca36aa0abcdad015a33e2040c03b00ea02041ac8437081602cc2a98005063a362c2ad80611b5e35946d9824304fe08b419586dd0e563b1c4678273093e055c6bc827b1b6a192c3268951072224041c38daa82af00ec03a80811b16154c00280611aca08b41ac843702ae091c0aa870f1b5615f460743599a9e02bc6d6408180ea00ec0408d8a860b156c728426d8ab63a5a0ecc1d906561b743958ec702ca14320ecce55060a3a6a09ac2311c49045e5ec801f19a5020603a803b0102156c6d7408180ea00ec2a9800501020e0c0308d651b6608b421f8359065635e436e826c810302cc03a803b0aa600146d580611aca36cc020843f0b860cac60786dd02aa3b1c13c8d7880eb01d404084a50a0223cc2058cf514f6101c6c683d518ce364c2c88d75022e054c0fa801f0b1a1dec0fc8b8b09a23662040c08100ea12f409a8d4b1b2636542ee85910b1a3be46ba8d991e7a058e0e882fc8103040c059813502fa01d453d80b11b2a090c21f8235080e36341ea8c671b261d741e983cf02c61154436808100f223543e2858d0ef607646cc440780ea0bb62c78d92826b01d42b18d608233007c5c84075823201d41768135072f04dc0e7c4350aad04de6ac80ab1a0504d608c80750ac6042667880ab1a8d01d609a84dd026a08b4084843f0232156c1d7832b0dba3b1c1398075026e0ddc0e780af065f165c6be41cf823204d4084843f045a156c1d7832b0dba3b1c1398075026e0ddc2cb8d48826f04c42c8858d065e35f203ac109026a10fc11681190ab60ebc19586dd1d8e09cc0be80b30486000403a8265026e05540e781cd06960d6c34e870f0ed616741a280c301820c9c2f1877b01da15a402287c700a22d920c5c01f1725042608c8108826b0e5c09a823109061da4059843711e61774373885b044e178c08c895d08160c7413f869f0186030405e8261057e12340c58553000a101c2c885631ad9101e0308d5e831709cc272829f0cd607040e781cd0316026414086210c4e244c09dc2e10a31026637886ef1eee1ae41de80f302760264026877b0f89062e0c58242872f04642b184a28263355c0578dc4823304642038397045e04c4254848905e504c609881190b1e17c21cbc1190b1e154c00280611ad908ce2cb8d82826304642cb84070ab604c46bf843f046608b40598103016214cc388876b064a22c41a58d8508e20d1a098c407087e08cc116811900d20994388876b0d3a00ac19385e50bc603040618397091a098407981310b26250c351440782320b162c78dd48467154c0028061023204d421f823103da357c6048155800222ec0f48273044e1b9434e870f0186101c19341198aa600140aa82c5086a046411986e700c2118c13c8ec709dd118e0aa82c5086a0464201810302aa102c0588553000a018408c83d51abe29cc63181170eba35b400f8b8702a607e40fa877b0a460a5435d82e58b1a35ca08cc155058a10d42a9800500c2359c298822f09fe04646bd42c588c6055420582e51b7a360c08b83d51a0631d454a875d02a607e40fa877b058a0a5429185f8858b375435d858d1bb90556172825d07aa0b141a681550896108e2c885f082ab040c00f8553000a018405085f502aa09cc0e781cd03f207d40e881e70ef209240cd81b7052a2a240568a5082ab154c0028061014214cc3b9822f0ab6110476386dd1d9206140c181d1033e072c0aa819b03ea09242f8858d084633f408b8dcb15121aec293875c89171dec2914423815a167c52885bb1a0d0b961728279084604ce21f8231044e1b9436e869d0e1e00ac3a18ed30182030c19283270bc604cc24583eb0bf5108e23182e585ca0dfe059840b07810b962a9800509420b946c1843f046201846af837f0ab60cac6bf437f846202cc08186dd044e09cc13e80b1065f154c6c384c30aa2169432542e5894202cc08185e9087e0b941bf852f0e22108c05842e5846210fc05981030aa6001418e835900c20b9412181490c060cbc2748c268c07108c604878b1da517a625085e90c0316346ea45fd8f6a01e440045e98aa6371c2f48ddd152a179c26185510eba054c3af85a50c8912862508dbd1af60d642b18d6686b308c421f813704ca01d4388876b0d3a0d5c1ac835b064e178c76980c10186138c2fdc26101e60e7439086a684671ccc3888413046610422f4cdc7152a17a22fcc01f173117de00f8b868beb2e4c0568b7481f3054c0fc81f5000203e22f8cdc5015a34022cfc0b114a2341c2cf8d04858b0b1463745e99bb6167c6ee4423864e0c941ca834b08460e422eec43709fd176e1a380d70c1102762c8809c8b971644714442388460d1a2e4c0511055171611889368b8708d421f81ed873207b22e0c5911d5516f621f8ed28b771fe422f859a8b4f163467145a1887e3482159c2b3047b09ac11e459f88e2166a203c395080d166e1a488e70aa60f4c481458b899222622bec399064d) (ReplayFast.packedGroup 6 0x7446c8860d0886161417e85cd014e2e7c63f8c1f01261f120efc02f01f203241c181df1ac20ebc2ee8ef91b2a3cf40e882fd0b1e37b207cc02f1b2603e42c68d9881f3108401780c9088236341ea8c670206007c53d815303ea1aec0fc8295016203e45c54441805e0bb2210c02f09ad0ebe2c785931cfd0e5e017837784ba36620c8c02f06ee06420f3c1e7050607321bbc02f04bb16346c9419180ea00147868d98826317d46c0858d1b0d032601780b99aea027e2c88d92812f165c2c78e3c812b165c2c98d86805f00bc1cb4081887e13a2017c081012e08b412e806901fe1a743b5871100ea00142ac817d0166025404f8dc90262163c2c683770566372c0aa8dc7087e0d3419380c1064a17942f183af072a193c0c880c9072216b45c985eb0c8202e401787c8877b007c5f34397812a12846b44191800206421a6c43f1161097612e80818102025a12ec0951afa02540dac591026105560f488bb11320ec4050c63f0b69025e03a8005012a05542ac83970142027c280831d0be2163c12e834d0bae1aec04b80c90492066c0ce81b9036a07e414a845914c103262998711045e01d400285590ef208940e886dd039a3b2432181830722067c1ca819b06460d2c1a380c90b11025e29987730ed61d4c11785f10882183c2f0864f012e1b1476282250492066c0cf85730aee16dc1a5892d081d025e0c18185033e074404b8198872f025403a8155151203ba0aac0950896025421140bd9dee16d204ac625012a0e5a04bc2130b5d025625084dd012a35cc2c68d6c812b02cc250809f063a1884037827f078202cc12184dd086e07046b88d6f18c608c421085dd02aa1a7c37380bd0182030c42d822704ae0a74124824d033a0a043af877b1ada1bc437789130f8a1c8c33485ef077a1e042c78095012e138c1ce43978c4a0e5c04f8075000a175c2ac439789420e5c29181cf1baa163c6de806f020602c454a8c7502a61aec0fa81f9052a17e407cc75d02a603e42454523894235b417284a11ada0e5c35d858f1ace01bc08184a1016229cc63181530eba007c0fa81f9079e2e1c14a80f9014a148a1cbc3970211189625086251abe189e0e78d828c4b16446b681cf1ba9167e2c8859e891312246dd461d8b2635ea28fc6af1dcd1286250809f00ea0c740008425094603bc29e854b08ee1e12252ca9901dd128628f83d5094201d400084a48c2f2e242b4c01f18c912862c88075094112962b48c6483bf01d40028559063a000425280ef03c602ac0ef46158b2235ea2fdc075094a17ec07746018dce19fc00082790452089c124822b033a064c0f881d1038d15262c784888a3f01d428f85490afb2a1407745499af616446dd451f80ea165c2c78d8109732a4407741df8a8a153c29e83f3039a0ee40ef863d0b69129603a8090894700044c5449b85f60c0c14981cc847329dc11c4467845a0a8a048c00101de078c1818309012111662a5854508a6147a0efc0ef03be151426741df81de0bec00080ef03be116222dcc870b1a3212203c3cf07a612e414b436b886a116a120c0011ade10945cc41bd800204242128406813f027c03a85190af9027e1208075000a15642e8809f037a0d66105860084f71c9c233420b886a082a0decddd086a08bc15187330e2205942098327037a3702120c075000a15642e8809f04820d6405980ab026e09ec6ae43598482063c26e813704f710d411784f905461b943b48733044e25743168412848309ec05980ab01b604dc1208d5c84f7063c26e80db026e09062538435045e08361548412831f137468340ef8002078c39c409f813e149c0778075020617a41ea8359079e0f4c0c7836b0a920834120821f85f615141818293043d090614b8153075a07d40fc8391052a13ac0f385b4841b01d425282cc831f01d40008d6b18e210943b340ef813e01d400080ef094608341d740ef80ea149c04f818f01de02cc05885e907aa01d407780b30002177421086e7079e0f4c13d836b0a92064424d84b9052e0c0c539824103c6064a25cc3ad09720e4224dc0750002126c301cb87003e318a13dcd6b151a373c118885b044e0924139827b033635fc0d681da831f2a740c740ef81de29442fdc0ab14dd08e60008d7f0062357a0c7c0011ba600c46b940ef800203bc0188108813f027c08180b10a4e01d400085f5047216346b98a9d031e361a2fac5910b2a376211cc075000235b45488d81031f08e40f181df0eb2063a244c5971b01027e293848900ea00046a38d53016235746ac8425016610d4203809f0e1a1cbc20984a701b60f5400f8c608913149c2f484890afb372c2c68dc48913159c1ea80ab00ea00042fa8421079e12242c685911ae6361c0f185070af9122600084891ad917d6683858d1a0117a62f485930b1a36ea2f4cdc10b1e37622ddcd810b3f163c6bd459d8b22165c6dd457d8c5e064a2b4c42505ad155e00f8b9a8a633ba404f452780ea14660028f0c8a1b10dc27945019b9202b468244e581ce2942268cd5d0156341a11dcd5b015634120efc1df047512f600f8c72894b0004018894105f60c3443381fe89430004244c4250911126e018894105f60c340ff448998e6120e00f8b9688c7007c651445985260092212c6770069108621b88f2880f2dd40558b8487bb34040558d5686b311641a4420d9512))) (q (q (ReplayFast.packedGroup 6 0x28603f843700aa026401a80750142032423384a3014f163c6b640a19b7636fc23284110b221cac3998d7b1d921b9c46b84a31acd01fe02a8099006a01fc06d823b08ca04dc21a84110b2e1ccc11185fb0a5e042204cc035014e01d46d5809901da165c6bc4099814e01fc20180351b56119c0644035814e01fc04c8d8b09ae10dc01a85271b2e11943ab8395024e352a04cc0bf0132028421b803500fe01d407780550946164407f846502de1e041ca81271bf903fe05f80550b22375a077c0bf014e03062c88db0817f02640be80a1086e00d403a8005017e3c3406080c380ea36140b782388183028403a80990166024205fc09902fa029c03a80ed1af1026604c84ef0132028421b822d056a0d6204cc00500ea00d478680a1086e02cc03f862108160c7407780ff1abe35c423284110e561ccc34c87430dce0acc05f8d6f04fe08c43c1895d0bc603943c080c30182089c124824b049a19ac2708611053a067404c828081ff028407bc43701fd03be05080a71aca091c6bc40a180fe029c03a8403014200840de40a180fe0ab409b407f80fe028404f407f814203bc6ba80350142008c35d8a7b00fe319a077c0a70142362a062c5911d3102860628549023a03dc2f380a102aa03ba08ec0ef01ee119408e87550e6603142cb8d5f0a66360a08ec0ef01ee1194050811c818b03bc07b80a1018a05942c785e703fa095a0b2c5e702ab01d42518db902de10d46de40c581de03dc05081550046163c01a8dd5018a065a0aac465023b359c6de84350a6619c207bc0a1006a01d407b8075006a04740be815481ef00140b2859701ed0476050803500ea04742cb8165800a064208ec03500ea0474050803500ea00140d48165018a06467868dbe82df0d44058c4650f5902860ef80ef02de119405080b104020854132819100ea0084120426580ea373c21a84110c021cca12bc4651b9a06446ea421588ca360c0c88d7e8403077c0b785e703fb01d425141df814202c416641dd8046318a0b7c0a1016203bc01a8075000a07740ef811d02ca10d47868dd10c020d44399871102de104a0efc075000a3c3425141dd80ea06a60028f0d1ae1064621a841107d21caa050c075006a03bc0c8846501620e5c21a80230eae0e541c8819703c602840e641978d76318c33a807f83f601fc1448472832301d4058803502ab0014786815482df127c0d4831e82ab12946b8414f8cea07ec03f88ed03960a240dc8214816302c40a7843505cd053e077814f08ca02c403a83590eae3be41ca82e7045e19f40c2864f02dd053e058803500ea047413c8165086a3b1c3738358823b001407bcf0d1b0902c607781df08ca082c0c88dcf06a21eb401a807502aa03bc21986bb0206102c0588a950046047463a81fb00fe072c14481dd052a065c07b826301ce053c34983908323008c08e819118e9077e01a820b00ea05960028f0d1bb503be05381651af205c405381651af203bc6b280750c0236cc0cac7330e2210d4279416581de029c03a80ec81df029c0778d7902ca05c62cb8daa82df07442da4165814e0ab46d940ef814e0992062c22f05a20592034c51d1c6d0156293803581de029c6da807500aa35cc0108a9d000200d45cd405583be03bc6cc84d1045a029c6da843700aa1184010833f00d20c941aa871103461a7c77c86e70182030c0c28227044a03cc15282bf038a1a84377828080d308b4010833f064a03141aa87110d3e3be437380690182030c0c28227044a095c1528201057e071457a83e280ab077c07784d11b32029c6da8437045a10443ab872b0e661a6476487070dce0614192822700420d2c0e28054825b0d2c306858881ff13e407f40ef81de0dda05fc16f02e202fa077c595025a03bc30e80750b2615f46b340ef825a18741ee822d01de10dc03487330e223d72096c12d032a16346c041958b1a01d425c8d6c825b03bc1ee8437045a0d6434f8ef90dce089c31a88cf0e561c1c193832506960d4c02a40ef87ba029c03a8d7901de36ac12380ec81df029c03a84a7119e0bc4076cd65150203ba039c25303fa067202ac395000208b40348195030a0304061819f03a20154076812d00e601245b343dd83be16341ee44039a9e02ac67c420b886a08bc034835883bf077c10585911bb1077e10581df1b0d0ab621a840283bf077c15643af99d6163c66e41df841611040ef43598e221ccc27942d180d21cca156c20b014e36d2105c59505a216346ba82d10416040c01182ad19750b462ca858d06b2082c081807500020b446af842500422e22168c3af1ad9082e10580a705a2165471b420b85a2082c2ca80a700ea000456f8e551c0610d401884250fee39442988bb48417029c10585951ca90b4603a8103075e029c168858d1c450b46053848b04161082156c1fb055a0b42245c0a70915046e08d88988517227447687750515122e2c68ea6888311040fd82ac888716346d8444182060b42210c58d1ce50b4603f889d05a20a4a1e0c01f16f50ebe07781e309350e5e54a80ef1add077e0118c78832306ec47640a78816029a07cce0f0b1a3842064c4370e661c444678387064d029e07c80b307820e5c064802f03be36341ea81911b2e03e421b80b300ea0c740aa827f012236546b08243046a177427c869f1df21da406083211e7a23642f180ed033e) (ReplayFast.packedGroup 6 0x5ec0218a510106024c05d404f82f605e402780d7803e02ee4eb80c900462a0203bca8100ee14f40bb854f02f22a141ed83bf0fea213c05a8904810705ec0bb81790f8a1ef405a87b0809f29ec2a280430a96102c22b8a5108720c240bd817502f208c443687c50fd6041c0418a73009e243c0cb861f005a1be44eb40838086294421c85450a96102c22b817904621fac083817b0f8a05d4436816504b6035c487804f891a09841188439009e1ccc373885b044e009c15f80f301d60562027c48d04c2104420984fb02b61af44e3804e808705dc18182fb02f200640738f27086611345378a8914f6010c0be85650326074405d8413093e12a40128a85051e0e4433a8083145d02ee0bd81750e5a1b4c05d8a2f0cea022453b81f104f2071a041c17b02f20ca400f80828087006453d817902ee039c2268a891e4e29bc2198a73045e010c0c1817502ee1b1c3628ee11d8a104c0c8822702162002021ca73062a0c240bd82fb02f2067c02189d7034a2a342ae819b021e0952101c54b02ee15140bc80e7002207be22980ad01c507ae2e88608839308d44364187825e17f20c0c17b02ee0024036413382ea05dc092411f8ac216d2089c54b0a9e0cec089406782f605dc1f9806700d9044e1bc87b882030ea4080410f9e1a043a083c17502ee20ac4368107020a3b8a087c53d043d040e18b806081cb08ec54240c782fa02ee00f867a810701144eb405b82ea05dc18182fb015e0c3c328405982f605dc457400380b60c3418181ef02f605dc0368003061a0c0c0f782391e120c3418181ef00120164026854b0a9e0e0405d8083018e0d6c2cb89e8818f0c24186830305f6261a045c02b0d8d020e574835b13b9016e014830d060607bc1da80599626165c56d4029872a07ac0f1802903a201640bd81750ce6089202cc001018e29ca025cf3d087e1b22014c1eb03c600a40898319000e002c0258a5702f605d43398a3300120bec181830d0612282411181d1072a016424f838b00b62a841c980e51585016e0bd8177025e016c34686b1021e01e404187ba80b3295c55a817502ee00940928273154204cc566404b83d600a40898319000e00242d185a9001605d40e8839502ee012c1c58025024a09cc0e48199033a067c12481810d8e1b143478ec50452283c52d8ebd1549012e0e8804b00b20e4c53740598632001c005817b02ea19cc0e8817700b2048c13981c9033206740cf8039049206041a286c70d8a1c3c7628327040608a40118afa80b329540728aa8809722a424f8319000e0024005854b0a7a0c242a281030116133c786861b12ce05ec0bc80590096221c0cd834b06920924191845f0e1a1cbc20a8b010ef22d2a045c319000e0024005855906120bec2e982550412066c02cc19f125206040c386c70d1e016c0978a50805307ac08981e303a2047c24f838b048216a42d1817b02ea00a404589d1063a153c02c8491040d016618c83951e1201641a282078046279202cc31d0a96153c1a5837906460d24386866708be1cbc20a89ec80530c6418e83950a96153c103889f00b200a436387d70302067c11585871e120de400f8667147d08ae00f8a42840f05ec0ba801f011628ca02cc0e5040e10cc01486c7030a08ac00f826e80531a3c3878323003e00a402c89fe8483044c18c83f0822707ac18e854f0a8a044a08fc31907e207ac0f185a902ea05dc0928025063a0c0c17d8055003a0a4c08f85d508b107ae18e817502ee0c0c2a7854505f6019c1dc81eb071600941208125051d090601a8241015e2a22120c02506060bec14741eb83d605ec0ba808b044b28bc10dc01f13ad07ae033830d060619dc0f7406783d6019c1118395076216a42d1821a84470c740e883950a9e15141c183b903d607a42d48067044a088c06383830a7a153c18682fb07b2227c0ff8199033e24a42cb87ae8477165c53b42398a7a05d40bb83030a8a0bec11c823b0baa0a441e4423b8a7a05d40bb8545099a132c32181228473152c29e81750606153c17d80250a860a3a111c31701be001c01a8223005e2c02111c30305f6088a112c5971561086e0e88abf018e2afc18182fb04360c5c06f8007006a2cdc111c0af084e0a3c012421b93d20c742a5854f06f22c941a98929033e069410d40c782f605e4063421b8b0e2cea10ac44f08a20a5a108c20f033a0b7c14a420f8336083c0ce40a9843602a2100c48f09e20a5a0fec2b70cb107ee37f873d095d077e0d981f7033106f610881ca8353098c1854197864209d42f1419191b6104a0b7c8ff07c1059600d8788826f0b1c09b41558572048a09fc5b10b5a0aec2788658826f123c26d412d89ce123c2878296823b3c9419a848f0e6d04261b4894b0b0503fe1d5833481df10d42d040ed827e01aa06dc319065900de183803681a30c6c19640c9801e0342048c58f19a102160fd8675010a0242061c36f0b1100c62af8030817f156c375829906de06ec2898589092611da05ec3170d69028615184fe813306ec096409191da07ec039869480ff08943b786e503a21c3c05e40558632001a01ac0551b26015401a858f1b19015604c8075014201fc0598437017e0324233805502de35ac2cb80911afd015603f809900aa02fc064846700ea10dc0598d710122165c06140bf80fe10dc0508055013200d46dc816f1b7d)) (q (ReplayFast.packedGroup 6 0x95e03a8cf684a701d401d8d9a84a3156c03a8da0822b01d46b140f58156049c264828d05fa193408a80f4849b12c4021407d845e092a001c00f124e0d9c03e80030689092e0d2818282b712640ad41b386ce06ca0b2c5d502c906462ae8190820b001408242458ac2254a07fc01501fd090600684248353174c0d4423f89d60ba211dc1f50959084e109819883d70c5476f40b783d602da11cc1ef087210fc7374041826a39d40208e0c846f140c11b4135826a08b41178d3c826b04d4688423788fe0cf41f3827b0de9076628a81d8846b331401a8cd4843308642e7422b8a2212dc1e78042844b094c128802c844700247904101875215840808495067100fe2b083a90b7e057401f421f8002000c1a3421b8e1e3b841b542178ba610c206bc4ab0a3e1fda01fc76d007e0fe406b421587aa0724474815d0b7e009427380ac84230a240164207862e00bc003420380b60ce2009c31b0025018e18d8063000d08061008cfd087e367a100c439086a33da083c27104d103be07781071cc507be6968d31086a34a20f5c5390a8e11d20f0c3a10085076e1a8868083930f3c46841bd85560b8c10781bc838f11bc2248042837b09ac01641b787a20e3a0b4c51b010e05a20d9c92702ee0d120d4c001032f11c40c9c431085a0d24473851109ce1fb402140b5855602d2001c513000501f603e88d08323230c462836502ef144c0bb41898ba610bc21684b108d6010a0c0c51b072505ee0958125055e05420bcc22f03aa1dba0bbc019066a3c941fb80d682eb049416a812880c7263426382fd051a018c094416f86b60694568416b9c4208bc75140298aa600a42184165898610ba0adc54709260d1c1f0415985ea0c040ff41558526091416981ca826f11240a981370a7e14d41a18561124a174c23d415386660cc40008553085d04de214842b0aa62482099c55d1dba22d413888c1118504b6158802c824708d421f87a4823b08742bf8404822716fc2b088e9009e0402088c1a709920a344a240a987fa02a2087cf010309042e4788e171c5e10fc68940ef81de391421c8d1a820f0d7c72541058076156207ec28302a900e618b8349068e06740cd8007007203f43c2858103d604ec30540fd8a6e12640f584090c1503ce0d981b7005903ae289833507ee000a072c31b0311038e0108ba48007000c08e40d780060852064c0030401031e00181368177000c26d40b7800604b205ac003035102b6001816e814b000c1084031800600c2049c003080d022e00184548107000c2cd407780060b02038c003121101b600181da80cf000c39f405b800605aa02cc0030eb9015e001815280a3000c143404f800614ea021c003052d00b600182948053000c1a4851111ce10b40b982a6804f1dc43a8860f004e16dc2b98571033e0d2c0cd83470492117c3fc40278c1e1dc43a8840f0be6117c124834703360d2c11b402580060ea42b0833106ca0d8c1b0815d11d20a5c27585ad0b6a0864202401b814a085c0de4017801e0152009c5d30ab1000e54a8003145e2a440bd81750b2201da001c0c700060c24181823e8007006c0138025145e004c502800302fa005c0168029012619ea016c54b02ee15140bc81ef01cd00a62a5854514a2117404140178a96151400b800d14a211744eb80930105000e00d802900060e542a5854502f205dc539804301ce114c0128a2f0722107401640438026281401480270036152c0bb854514a2117411a85c90105004e00d8029072a009c53f817b02ee080c0388a51002606040e88a7313ae08d40458f3c80070e5453f817b02ee2a141cc8a0500e2016407e81e9000500a60128a2f0036152c0bb854502f200a40738453015a00b6071800b043500a6013801b14fe152c2a2817914a21174041805b064e00a43888ef9008628141f98013001229cc4eb8235064200b43f5404394a2009c2a58545003611740418025145e05d40498079039219ea012c0270036152c2a78545004a01340218a5108ba013c02d83b900a2035c02b405b82ee05e4480884b016a1fca02bc04f003629fc0138a89006a3bb424f813280a3006c53f8027004a013c19387110d3e1c2c345804314a229bc769812f046a015c33d404f8036009c012804314a2152c2a2845d010605dc02880bb1055010e2a581770a8a05e40738453015a038c00589d700422a044338a850b1e2a42013c01b14fe05dc0bc8433087e1392012c01b14fe05ec0bb8a05004a219c540802700da00a41f94027940a29fc004811313ad004e0bd81770026078403340258cea039200dc17b02ee006c50280151ea1006e05b8a2f004e10cc0278a8900862944064801b004a127c20e80eb14de016c08840eb82ea05dc091401b8086294405b8a2f009e006c54440d7815e13140994027804e28bc05bc17b02f2035a013c027009e2a240218a5102ea05dc0bc8a7b0462006c07580b70fc203cc3f340eb82ee209402dc67514f629dc02d827914dd006e53d823104e6089c36e8ec902f605d4075801b002a29cc502822100ef19cc53b4027809e2a240218a5102f2020c03b8a2f01921fac08280eb004e003c4eb410582ea21b40bb882b11f203ce0828a6f015e048a075c30305f625ac33a828e8193010c52880bb846229ea03bc04314a202ec0bc817b00ee032410d40bb82f605dc3e98a0502f2) (ReplayFast.packedGroup 6 0x7ba029c3a900a500fe2b0803e82b714dc0ad411f8752047a0a1c31b03e102de20b80b6828331e42c68c728213155c2c68482808f02bc023841f0aa60a5c08480c3063602bc003814108de12fc1a4851b0856081406e812482830504021814300390a6e00f8bae82830c6c7bd80af008612d40a042978c3624ac4c8429591ea2e32149c1d51d9d0506003814102e901260248b8a828702bc29a8143096a05d2031c0af00c50a4601d80d0851f065c5f1428d82c6060a144c22d086e106213acb91017a36aa11cc59704e907be0f78239086e39ea143c43909d107ee3878ee1064e0c94208841309f6135423f83eb03f50a0e18a8efe850330d45e882231d0909ee2b0833081ff0ea42a8404f8076036a00ac015009e03fa137c3a9024d04462648127051a206417e85ab02220b84324421f8076087a0edc437045a3d0a0aac25303b60552133c1ab02a9099644c83b111c222ec0f981e90c7e05ca130c01100a9097e11782791d99040634e83c6807f00fc0804257801e044a129c3d3098222a20e2c1c50dad094601d82c2826704cc46188c507f6144c1ef424f8c1e06942bb40138052004a126c03b0a31060e6a8858f1aad048636386e50242060a061c1bb018508d62b080ea80bb113402e40eb801e249c1b380eb068908ae1cc85c6842f10d42ef4197862a158478640b186a602c2023c5d3032d01160238044818f174c21780c7042d05ce2da81730b6506262e98189097610ba0f0c3fb0b7d05ce2ad862280a7158412288e900a616c205dc3d10175014e15d8052826f04dc222836303c205cc1984137839208ac0e183d3026d08c622281c2840b121c21541c787a612040d54153840a11bc23481db079e0d0c0e381c302a50816468846f08d2076c102422b839208160e1838c80e301c4100c01500a907c601d82dc80bb003c1b3805c83b3192c0ec864483c3000401d8f2483b70e9c0f04155871e08ac1c840f5835603d40aa838e83af0e3c1c88155879e070a09bc137008505160a2815483a7158c12041c588de11a40d541c3897609320d5c3ad0746010a0d1c1ab035a00b2080c3a9020223a419c870308ad06865e6801f0469067e02f8399071103a616384950085032e327895c816310d4058405f80be302a030c1db081a0d3202fc05f0ac2303202fcc1900c2156c60a822f00be032c0cf81a5034222fc36f86dd0d820cac2908433086a304c01d8553085a117c3fc80e917f600a460240e98336303c01d819900520b645b6825504d603a20d0c8b701970184117855b182a03640c186c70d8a1c3c76287471d8e0afc0d08433019506862ad8c1500c2017c0d1822f01b2060c3628ec51d8e0afc3a386c70e1e1b0c36081a10386032e19388b10bc61794309829f0c5613840658652838700ec2a9842d06b60d2c21f8c0f08be09240ce8471068a1d7c0e281c316d907161398553081e256c318864f0c8e30720e1c03b017a30120d0c55b182a018402f81a306b606842ad8c1500c2017c0d18357045e060c3628ec51d8e1d1c3638ee10e1e0c9c2f2829f0c561384329878f0e420e742c78387082631120d0c43f086a2ff461d81a116d5068e11781830d8e1c3c361874501b2092401d855306aa038421981a308be10b461d819b0bb6258c62341a3845e060c36186c70e1e03841aa8c13181e10cc01d8553085a11c40e18c1a834300ec05e405f80c2156c60a835104620c9421e84330402171c070822f0076154c12780d90ef2067c0d081a300be117c2168c1280bf22fc37087310dbe1d14389834100460e141f2819900be07c438e87250e461c7c36a8761038a15c42dc8204838b1b6c0e2866d0bb2075c17781d30dfe142427e83c50c6e16620ebc6db038a075c2c883cd0a4a142428582cf0621071614d81c503ad093e030855b182a0d4411883250866171c070822f049222cc0c186c30d8a1c4c3a28ec50aee15d430686130c1e0fb4128845f06820e1402f87231d8e1bb415f824e84a300ec2a98609085a311a118c061045e0fd2030c5550aa60184604400d807615540068006805300ec0144129857a04a2014c4710051080621d834f06490026004805481db0044076412d85a604b20d9c01f17a905f65ea801f199901f6150807c82ef03cc0cc4115868a05dc1a340038366000a038c03b00e103d64718391075a010a05dc3d7008502ae00f8c8a80eb0d8c165403b8ac200ea024c01f18cd00ee01d80751b4500ee02480750076366c6cf858f0b1a36746d480830aa2130c23483ad01750126024825104a6102c13780750aa636246a680ab022a095c100858f046209fc6ce817d07a6024c2b1815b0486243c3078da70b2211b46bb80f504b105f603a834900b2117c23e82a90821045603a85910b1e392c2c6826f00ea154c74580f51d250126024825081cf007c5c640498092158c08a404984a601d40be82610b1e16441bf82571b4a36746bb822f00ae07d40fc837d009200b435d808b8b1a36a2024c05703ea09bc132807500920364124801f090a2e32024c059079e0f4c045826f00ea00040cf81a503362e34133804901ce097c1b68313113109be13d826f00ea01bc13a427b8b2e09ba13ac58f1c9109be03a826f07aa01bc138ce430b223a22137c07500760bac0378e4084d3163c662426580ea31a2130c0751b11096e5d4801f1919)))) (q (q (ReplayFast.packedGroup 6 0x23408e40fd80422e742c88ba2811b023447483a902ba18ec24f84b7036e047c12280bb03a208641b8827b0866125c20984d90279014e0298e2301fa38320a8c00f1c59053e0078e18826b003c7194133806a35da094c0311cad04860108bb28153038c710408f80422ec2044c19d05fe0b6c04780890152066208ec131010a0a2c0984095839e2e0a03cc09500f1042e0108bb881f703dc0108b80819f00845cb40ab856204a2007c00f00260472027c04f00ed003e17280ab001e033c13b8d69001a0acc6b080fb19e2015c0fa81f90bba1b9c35d802d090a17146b740fb9a1e099408580931846052413f8e1b09da377a067c0ab046a003e05582e501c6003c2c78d111c42384c21b80351c1a387c0048c250b22380c0888de106b21a7c09a8ed2801f038c07d80ab001e00fa055c0cf0156163c07ec0fd019e0474172814f024100e6236824d044a00e2090c12104ca04ca0a7c0cf023a053c10a8baa829f007c10a8c9080eb085403a4143842608743cb40fd819e03f42c88ba481fb007c29640cf80de04741ea85910b1e3812057c0af002603f40674137862e0d9c10f8efe81f7163c70f409383ce015c02c823b03f21dec049802d06da03ea099c01d040e096a090cbab003e324208ec0e31ac902ae0558ba6821b0a6c64d4103892e181207ec4c51131033e0f38393098a033c46f8151024a06041f040f5803e2eb2071c1dd00de0b3206fc42f0862037422380b681b3069c04380c9824e13240bd405384ee014c71485971c1102de05b847b0a2e0492029cd6d019203fc1d485bf11d2014c0f081c3046209ec1b8811d0c460662064c0d70b22032206bc001007d032600b80e2817f02fc45d40c38186037c71940c38b2a163470440bf91c20ec40f9889903d208fc0b940bb817606ac1c740ad817e02b42cb858f0186007c67440c3851639b205fc0ad070600342c78bec815b02b41c180bf0b260ebc0378094817f007c05f40ad817e030c11680ad00620a8c2cb858f0e661dac00f80d70872234c458845f1186032206bcce700de39aa061c0ad0706030c03a81910b2e163c69140c3817e030c2cb858f003e0326733828b19c9030e05f8031070600340d280c3045e01f415180d904e61ccc3a9876b0492258c4ad819b041e0d2c32781bf068e0d1417b845f0eee2512061c0bf04660a2c06440bf8b1e0e0c0068b96815b00c405f81cf015a0a2c06180c98b1e007c67340c3806202fc0e78383001a163c5f540bf815a0a2c05f858f003e331a05fc383001a163c5e840ad8b2e00c411c81cf0af500ae1168437005501d62ae8317029e3c34099405b80262e4a01bc03700b501760058f66807b0d7c01e4037853208242ff80368087012c69f400d846a010c6c6800d0086017403a40a1886e09f406b40758482359a006c05d008600346b3405d80ba010c03a80431b39020e2e58e0480eb073c6de405d8086004c6db4043846a074c021405b802602fa021c0a70062010c03a40458b2e189a021c2ed039e0b1201ec3cb014100c6009858f1b8900a66cf8013802600a41458030806f156c061403180520f54244802907aa00c4041859e8063163c03c4029806e016c01b80310086020c01481b1007900c60228130805306a42e98471008600c4466834700520964473824102b60e0201bc0ad0192017402185e7006e0462022c5d50206010e021805b008a02b2064c05d002636fa022c043008a016e0a98137068e0d241e9805a808b010c02e8045023101e66e085951af5011e2ca8e048087010c6c98047008603242c6800100ee3662023c04300ba3632021c04718e6011c6b680c9008e000407a80fd00f21314067805911c60f4c02140798002355c13e801f172e002c0048d01182e08b4097859502423604359805700b20acc0a4810d0ef601e43da40fd800201dc6ec40f580ba36ea023c047019202b42c6800100ee31e2056c05d18d9028e2c68cdc808f032402380a30b1a000403b8d72814701746b340478b1a0324051800100ee36a40e2805700b205a41e783d30286154c023800100ee01641e98ddd045e35742ab800b0012341c1598149183a10fc09780f50fda20aa051c58d019201740568dc100020cec2ea80631b3a060c00f8b9104ea028c67d81af182102b602e8614808705d427b80ad008611a42154047898a033c07e8047025618a42838efa8287064c23481d70a9a010a064c0c918e603240cf858d18f1037e2c88e0a819303240ff80550076007c5cb814300b2037c0e38427072107fe064819f00aa16340a18059068e0f4c07a836d0aad07162c88d8682cb16342c88cae8193067c2f440838986175406f80290076020c0b2846f03b203240e283cf071906be11682f30d3a3b4c21f8dbc833f3c8401d85d501bd03ae2c88bd081470c5c1288558806f00dc1288240806f06bc01b896f1312066a02ec20503fe0814176805d0137163c639405d8baa0344046805d00eb163c6d1405d80760c5c2c78dd51ada120c1178ebb05e6017c387871b07320c8c193834b08660d1421783bb093e067a022c31700ea249c075800f06ce0174237803b068a011475d83df0146026a102c3830bd100f609c83170ac6078c2ac87970b5e16c427a803d0e1219620ffc5d5020506c64be81b103320b6417c825504c615b40f181fe83e3007c64f41ef863a) (q (ReplayFast.packedGroup 6 0x40406a404b80560a0c02580911995018611683c08097018404c4041803e0c547608b68805701cc020802b010e01dc020804b048e05f2015c0730082021c039804100c601f4046804b008200ac0428041009600ac121827f00c900ae6668b7300560352032c43f045a007c03280bb17ad01f60548bf100660342025c0410095018e020804b00c602341cc807d03060bf40e881db02f901f611681ed086e05f2031c083011a170c08b404b8782315a020c063008201dc0048c3b17f6091c619404180c601046998cc31d0230cc11681e51d7608f40328e8507861e8a020c04b00c601f40208243187e3a8c13f8ebb029a1e9203ec31b1d7630e42c78c3c80c7012c026806300fa04440a48041048634f47438ea304fe37d40a684e880fb018c02580411a7a3a1c74d8ea3086e0e640f6828d03b5018e041807700c61754026804b0082090c69e8e871d36334c0f6812f073210cc21784b30296209c19b882907863a9a025c24300fa012c08880090292020461d820b1865020611782a30e661c440408d0b1bde14346f9408184fe090c11780811a660a1c7414081848608bc04780811a71012e03e827f0156315c6618ccb02463aec5f885c30732060c0b1804a815708bc03e827f015602e47408c391a6e048c75d40b980ca02e475d8c3b17f630cc61e843701770f0c48240b98f461e941e18d3b1d0a10dc75040ab80fa09fc11780b91d2a3a04032814d120a2c9c591822f054602ac39987110bce1d940708327073608da05cc0b90306206417e81f903a21de4124819b03ce03ca03ec31b1d7601f402f80d080fb020c03e80b980f2170c2c78d3a816f025c23180b1812e2eda039c1eb00e5025e0cb80ac810f021c661408d97a6007c665405380a636aa039c0730c2e02f46bc807380e6023404b80bd052a02c463a81cf18dd02c62fc81cf0315025e04b8cc31d020c6435a8086812f025c6668ccb0416334a055ce9d045e10d415187330ed61d94458895d0bc609b432785ed00fd025e04b80a9803e2e3a04cc01f17a5025e00580551b5502361c18053001a026c2c7848280c3007c0304087803e2f2a042c01f17b1020e0318077030501ce039807d802601dc6d540798b1e3a12039c01300a5011600c804500e601bc02785ba80e70064022804f0b39011602280190ba60414022807900e6011203cc08500f101ce00c85d300e6031c25884bb0176198c2a3846b02060622030c58f17ad014e2c78db0808b01bc2a480451b1a01bc00c805305220064022805301ca018404381831af60c6c2c882791d5a3ac403e8bdf1d76020a043c01900a617540098975131a131c4b581d9091e195c05b80df08ba05b415e4061808a359a029c06f00f2011600c804f0239006600c83d5008a01bc0298128808b006403783d500c2021c046804507aa01bc04b808d8ade073c2b54087823a01bc043808d032e08e2046c08700c2006403780ad012d021e08e801907aa01bc043819704e1021e030801907aa003403780871cba390c71c8bb71cb6158411782a30e661d4c3b580991a3e064408a808d1cb1026621c88d31162117c4618e58811b0d2c127408780320f542ce40839d9e0754621406180c2165c037857880c3006403783d5010500660378018807f10d426f40198132363c04c801901520ecc01d8005023a3c3401f8e65011a398c06b8e45089608bc21f808700c2397a01fc053000206d401f8279084608b411386e50dba1a747648591030a3acc74681d5087e05846224099813216ec00c809901ae04ca04cc59d0032035c2c880351b450236730858f1cad01a6750858f1d29014e19785c080a3031472640198a9200646bd859d003300640288e3b0b2239e2028c0190766015400c80a900d20144005805280a301446be40878ab6398c15187110ed60b2419285e301322ee2028c05100aa007408e808d0b22311475980f11bf10146004805080d30064141805382160146010859117cd0066029801900a2021c034408f80820534282408786ba0ab41d2405181560144004808e80a302ac02880530032015404380b10016023e047859112ed02c60f783590d3e3be40588d19185614a471f40b18b2234bc61882211cf902ae02880530032015405580110012226424f80b10b2203ec0108bd0816303bc1e5820c815702ac00580b1024200841568bba8163164406740ab815603bc1e582a306b2346c6168ed30d3a0bca055c59104f2022407b8d4305263002044ce8f052630d2028c0510171021e73885911c690146029801900aa01440088009023a0c642c5808701c63c342c880ef1bca0f2c5ce8419028d014602a811d0032014c055800b00a203f2043c0870b2237945ce8deb016237a2043cdf11c022e8c0588dfe80a30c6402a800b0992069c09383d7035601442e88f0d1e12017c2d2864b04e6021c044822f1d8e0a8c36e81951d922ecc1258e46811300845dd40878b22075476788b880a3049c1ca81a70776132402a800b011207dc043847902560494139805101a60374064837b020e1272064c1b90c32066c24e8249069608a436f86e50e261c3c29583231b4d02ae02a801d023e02360ef84c901920364046815f019a05dc2e880510156192a08fc0e30b22379407b8d0881c737c407b8d0c811b032406c88a680a7038c0bf40198706015400c828300a6) (ReplayFast.packedGroup 6 0x460018005003e01c40098c97191a003c0088206803f004c038801d0022081c6b14015802601c409a80251c39000e0028015003e004c05e803b005e000c6b1401f800a180a00ac0050002003c00a800d1852030c007802b002605447198059079e04dc0a780a10126378a00dc001000a043200ac005001e03d464b400b802208ec0f488bb01da0514035400580160014221400b800a00046da4005800a09740008d99000b00542ca8005002a00042c88cea800b005400080050b2a007c00d4005802a00042c88005006e16540164005800a1654009802f1d6a13746a2801f00162fba002c595028600147484015800200540a04027804e31e42c98cd8804f163c05140178b1a332200ac001002e005200dc00d1735005e0138037002e007c01b805a802f005c00080290036007c0e78bea805b007c5f740298b1a155a013c013004e35f400b80270026000416b80291c921374017800b1a4500a616b8d770b1a004c01784dd1a4e002e0058054804f005c009800100ae01640fc83d30212009c0148e8d005e088c05e877b188a0acc69f822d012637e40b38149030d00a60098029005e088c016858d189100b60098029005e02f4159858d002600a4017822300b2015c09d81431a8208b40498dfb029204bc41885b7105d009e0008013004e368c26e802f017a3402013c013011600bc05e858d031d00960178260802f08540008015801a007c00a80170b262fba00bcbdf002b16342c78be4800b15841d4813f004900060028001013d001e3b580cb00fd0006003800502e2001c6358007002e00541488e21006a00047094015802e00ec0038027002a00c406d8dac804f005c01d8007000a00b40188039004e036c1048ea3187609240bc403980620c6401d8f0d01b63a0c0b58ea31d4a3a7c151876b069a055a018c0351b3500b600b80018002044a00bc0071aca005c00380771b59009e07281b2802f009c00380171b360c6435a808e802f005c013c005000e009c042801f055a2f2a013c027003e09bc5d04027840209e40428ecf03aa2532003c005000e00c4016802680630014003802d001a165c08c402d802600f401785911b45006e00f8bd0800f0014003801b004f07041f7401b800e001400d80130b22337a00dc007000a02740038005042a164466381cf19cd001e0028007003600342fb8005000e006c006801f0b2e010200dc013003635a400d8013004e00242c88e8d188a0754759802d00aa049c0058395008500b612f8df8804f004c2c883bc803713bc00d80090382164401381cf186a05e4044824904e609e40ce84851be2056426480a50255009e74784dd017a350a00dc01f0036073c075401b8b222faa003c235042a17dc00f8097046a2e42002c0051b16001c0028013003600b40138e35006a38ea016ccb7006a32c2013c013005a0034013402d80b20f3c0168013004f007c5e08035177d006e00380050076004c0018048800f00146c58005000e35d400d800d0091006e013803900b20f3c0188b710012006a018ccb91962004c65b8c8b006232f401f8cbe804f009c01cc0370091009e0098d8f00b20f3c018802d004d00c602b81f504a61aec01c8266804f009c00f8bc2804f00c400f8bbf178a2f2410d80268063007c5e34007800a0c5c77f8048800b001c0028d650002004c1038d63007a029c6b34005800e00c40028d78802b00ec03d83ab002a0e42002c005002600041038d76800b00ec0028235007a02c400f8ca31e1a02b201ec03b0002072402c83d3043e03a41014031800e00f41488031009601a401a80791d01012e01d80db0062046c0888d9b006a3a8c61d815701660524040403d800e00f40188052807b03fc06b4031800a00ec78680010026081c0568031007a00340d0403d80b20f3c01e802d817e006e00d802c807b00c40098001040e31a401880130002081c0734031800a00ec78680ad006231b401880130076000c0028f0d015a0462018c1c900b205541b1821e800f001c6b28c630062007c05e8b868063003c6b6402b801e345200ec00f01e9001e0038073006235e40098129001a00f400e84dd03e200aa00ec01d18a100f600680b68063001c0398031194200f47208d1d045a012c2b38e55087e0a8c388876b064a178c1a5860d003e2ed40dd83050b11012e03b8d1d1c8239440258bb5001230bc1168ae114ea0e0c3108e4f086e0bcc34e8ed303f5012e116816f05120e542a88e4e807b001c039803119420c6400f8eff176900c610a8d77002600f46be402b80262ecc26e8bb8803b007c5bb40078056001c10a802b000e01cc00e805900ae00243bd802d80ae07d40fc82530d7600b43be836d04cd007602a82650039001e0158073001a001c018809718d900c604b8031003e2df2018c22d00ea004c00f8bdd17c22f6c21c82a30ed622c4147400780e600ac00980070062315462c81cf18b900c6025803109ba31a2025c01319b633140e78cd4800f00ac03980068083004c0208bcc800f0034003804b003e004c026803117b5013626e8bcd0b1e0a02025c01f00262de404a8b7e800f0c5c026801d000d01065ed81cf17c100ae039802b0096010462b806104022fc2030c111190201dc666822d01aa1a74769843919a5010618a8eff00c20c5477f8041062a3bfc03b81110782021400f8bd51742))) (q (q (ReplayFast.packedGroup 4 0x331c004800f000a005a004c011000e001400580e50002003c00480d107fe00cc117805f05461c44636858f04563392005c0010016001a004ccc7001609a2003c00518ce001c00d8005001a002401380150b4e337a00ac01f002a091c6264009800a31bc000800d000a006c003800907de006c000800d000a001c00482fd03a20ffc11784350ef2043c12483510412134a004c33b034e049c264811111c60f8428d8009006a00a2004c015001205ea003c00518ce006c002800d000e009c637801d003f0594654859519d5007601a83190039001e00d8005001a000400f8373004608242ad824907fe08bc21a82a3000d008e1ff802309a5007e00d8005001a000400f80250053337c2c88ca4804b0c6401a8009004a08242ad82491e1a00a46568cab08ca085a012c029004a329a014c591190a339c0788bf2804b32ac011c22f07ea0eda00fc00518de0c6400d8005001a00d400ec2470d6a313200dc00f000a31a200ac31900b900460028c66801f003c002809a801f00146368257001b001420d8000801717540828076800b008c000400386360dd2000c0051aca000400280f9002600140008003001600340048071002a00bc2c68e1880170014008800b0036164c023400b800a0004001801d192e002c007401d800a0004001800b0039) (ReplayFast.packedGroup 3 0xc000813903c6158c0e581cd00ce002409681ad000e0632004c56303c6181c3ad4005800a000c09c800b001201b2005c005035a000c0f1856304d60632004c285042100160008003800a0024001804f026100260e98b970b222e22002c0090b2e2e242c785970016074c0028e528017004c0e98002801300240e98b908013000c009800500a1001e31785cf080215040fe875a800301bc0004005808a0002001c01900030014631800518ce00040048005004d00060048005003e0004002800b0012001c0068003015e0cec22d811b073e0bcc34e800f0b1a316c5f985bd19cd003e62f8bf50b7a33b2005c005001e)) (q (ReplayFast.packedGroup 1 0x1c2c883d5097a000a003c3d50ad2000a002c001000600840608d78800300040f185630272072c0e681f900ce002415881a3031a02d40de4003800a) (ReplayFast.packedGroup 0 0x42a4800500061672002c003000235ea001c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26321 : (runProg 6 (evenMask 217) (s26321,get4 s26321 0) p26321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h53 h57 h69 h75 h83 h89 h115 h118 h119 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u53 Z2681 53)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s26321 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5060,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1212 32),Z6032,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z6913 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3037,(R Z7484 u119 119),Z3037,Z3037⟩⟩,⟨⟨(R u3 Z317 3),Z5264,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1490,(R (R Z6258 u11 11) u75 75),Z1490,Z1490⟩,⟨(R u48 Z2248 48),Z7073,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,Z7733,Z3331,Z3331⟩⟩,⟨⟨Z617,Z5618,Z617,Z617⟩,⟨(R u96 Z1649 96),(R Z6506 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7184 u11 11) u75 75) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3618⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5813,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1870,(R Z6760 u119 119),Z1870,Z1870⟩,⟨Z2674,(R (R (R Z7339 u11 11) u75 75) u119 119),Z2674,Z2674⟩,Z3866⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5097,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1255,(R Z6088 u119 119),Z1255,Z1255⟩,⟨Z2121,(R Z6943 u122 122),Z2121,Z2121⟩,⟨Z3105,Z7532,Z3105,Z3105⟩⟩,⟨⟨Z380,Z5362,Z380,Z380⟩,⟨(R u32 Z1531 32),Z6294,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,Z7109,Z2308,Z2308⟩,⟨Z3432,(R Z7778 u119 119),Z3432,Z3432⟩⟩,⟨⟨Z663,Z5652,Z663,Z663⟩,⟨(R (R Z1734 u2 2) u33 33),Z6568,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2457 48),Z7231,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3675⟩,⟨⟨Z1002,Z5850,Z1002,Z1002⟩,⟨Z1951,Z6784,Z1951,Z1951⟩,⟨(R u118 Z2775 118),(R (R Z7356 u11 11) u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4236⟩⟩,⟨⟨⟨Z187,Z5144,Z187,Z187⟩,⟨(R (R Z1356 u89 89) u122 122),Z6144,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2159,Z7010,Z2159,Z2159⟩,⟨Z3143,Z7643,Z3143,Z3143⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5417,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),Z6372,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R Z7127 u89 89),Z2335,Z2335⟩,Z3488⟩,⟨⟨Z704,Z5714,Z704,Z704⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6620 u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z7277,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3758⟩,⟨⟨Z1042,Z5875,Z1042,Z1042⟩,⟨Z1992,(R Z6832 u89 89),Z1992,Z1992⟩,⟨Z2797,(R (R Z7376 u11 11) u75 75),Z2797,Z2797⟩,Z4773⟩⟩,⟨⟨⟨Z289,Z5197,Z289,Z289⟩,⟨(R u32 Z1432 32),Z6206,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2191,(R (R Z7053 u11 11) u75 75),Z2191,Z2191⟩,⟨Z3260,(R Z7669 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z505,Z5547,Z505,Z505⟩,⟨(R u96 Z1607 96),Z6459,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R Z7155 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3557⟩,⟨⟨(R Z771 u75 75),Z5750,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1845,(R Z6708 u122 122),Z1845,Z1845⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R (R Z7309 u11 11) u75 75) u89 89),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3831⟩,⟨⟨Z1127,(R Z5988 u89 89),Z1127,Z1127⟩,⟨(R Z2028 u119 119),(R Z6860 u122 122),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7402,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5064,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1219 32),Z6046,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3049 u115 115),(R Z7508 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5272,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1507,(R (R Z6266 u11 11) u75 75),Z1507,Z1507⟩,⟨(R u48 Z2259 48),Z7083,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R Z7744 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z628,Z5629,Z628,Z628⟩,⟨(R u96 Z1653 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),Z7190,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3633⟩,⟨⟨Z922,Z5825,Z922,Z922⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6767 u11 11) u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2678 u115 115),(R (R (R Z7343 u11 11) u75 75) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3874⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5119,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6100,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2130,(R Z6955 u119 119),Z2130,Z2130⟩,⟨(R u53 Z3113 53),(R Z7542 u119 119),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z405,Z5370,Z405,Z405⟩,⟨(R u32 Z1535 32),Z6322,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,(R Z7114 u119 119),Z2313,Z2313⟩,⟨Z3437,Z7797,Z3437,Z3437⟩⟩,⟨⟨(R Z669 u69 69),Z5671,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R Z7238 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3684⟩,⟨⟨Z1015,Z5857,Z1015,Z1015⟩,⟨(R u118 Z1956 118),Z6796,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2779 118),(R (R Z7361 u11 11) u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z4536⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5152,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1360,(R Z6158 u122 122),Z1360,Z1360⟩,⟨Z2167,Z7021,Z2167,Z2167⟩,⟨(R Z3155 u117 117),(R Z7648 u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z488,Z5436,Z488,Z488⟩,⟨(R u32 Z1580 32),(R Z6386 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z7136,Z2341,Z2341⟩,Z3496⟩,⟨⟨Z718,Z5727,Z718,Z718⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6640 u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),(R (R Z7295 u11 11) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3762⟩,⟨⟨Z1070,(R Z5943 u122 122),Z1070,Z1070⟩,⟨Z1997,(R Z6837 u89 89),Z1997,Z1997⟩,⟨(R Z2864 u54 54),(R (R Z7381 u11 11) u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4837⟩⟩,⟨⟨⟨Z293,Z5224,Z293,Z293⟩,⟨(R u96 Z1446 96),(R Z6224 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,(R (R Z7058 u11 11) u75 75),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7675 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z509,Z5575,Z509,Z509⟩,⟨(R u32 Z1629 32),Z6470,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R Z7168 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3564⟩,⟨⟨(R Z775 u75 75),Z5764,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1850,Z6722,Z1850,Z1850⟩,⟨Z2645,(R (R Z7313 u11 11) u75 75),Z2645,Z2645⟩,Z3848⟩,⟨⟨(R u118 Z1131 118),Z5998,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2039 48),(R Z6870 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3005,(R Z7431 u122 122),Z3005,Z3005⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5068,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1235 96),Z6062,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6924 u11 11) u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3055,(R Z7521 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z353,Z5298,Z353,Z353⟩,⟨(R Z1514 u89 89),(R (R (R Z6278 u11 11) u75 75) u119 119),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2273 112),Z7087,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R Z7765 u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5636,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1657 96),Z6536,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),Z7206,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3641⟩,⟨⟨(R Z933 u81 81),Z5830,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6771 u11 11) u75 75),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u53 (R u49 Z2694 49) 53),(R (R (R Z7347 u11 11) u75 75) u89 89),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z3878⟩⟩,⟨⟨⟨Z160,Z5126,Z160,Z160⟩,⟨Z1317,(R (R Z6108 u11 11) u75 75),Z1317,Z1317⟩,⟨Z2135,(R (R Z6988 u89 89) u119 119),Z2135,Z2135⟩,⟨(R u53 Z3120 53),(R Z7554 u122 122),(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z5381,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u96 Z1549 96),Z6354,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R Z7118 u89 89),Z2326,Z2326⟩,⟨Z3446,(R (R Z7812 u119 119) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z677,Z5697,Z677,Z677⟩,⟨Z1759,(R Z6592 u122 122),Z1759,Z1759⟩,⟨(R u48 Z2469 48),(R (R Z7245 u89 89) u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3704⟩,⟨⟨(R u83 Z1019 83),Z5865,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1960 118),(R Z6818 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R (R Z7366 u11 11) u75 75) u119 119),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z4744⟩⟩,⟨⟨⟨Z262,Z5167,Z262,Z262⟩,⟨(R u83 Z1395 83),(R (R Z6170 u11 11) u75 75),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2180,Z7041,Z2180,Z2180⟩,⟨Z3181,Z7654,Z3181,Z3181⟩⟩,⟨⟨Z495,Z5505,Z495,Z495⟩,⟨(R u96 Z1599 96),Z6396,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,(R Z7141 u119 119),Z2345,Z2345⟩,Z3515⟩,⟨⟨Z723,Z5735,Z723,Z723⟩,⟨Z1821,Z6652,Z1821,Z1821⟩,⟨(R u112 Z2487 112),(R (R Z7299 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3799⟩,⟨⟨Z1095,Z5958,Z1095,Z1095⟩,⟨Z2007,(R Z6844 u119 119),Z2007,Z2007⟩,⟨(R u113 Z2930 113),(R (R Z7386 u11 11) u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4863⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5247,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z6236 u11 11) u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,(R (R Z7062 u11 11) u75 75),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7693 u89 89) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z588 u11 11),Z5584,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1636 32),Z6488,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R (R Z7174 u11 11) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3595⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5781,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1858,(R Z6737 u89 89),Z1858,Z1858⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7318 u11 11) u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3856⟩,⟨⟨Z1148,Z6008,Z1148,Z1148⟩,⟨(R u48 Z2047 48),Z6892,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7449 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1242 96),Z6074,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2112,(R (R (R Z6929 u11 11) u75 75) u122 122),Z2112,Z2112⟩,⟨Z3098,(R Z7527 u119 119),Z3098,Z3098⟩⟩,⟨⟨Z365,Z5306,Z365,Z365⟩,⟨(R u32 Z1520 32),(R (R Z6286 u11 11) u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z7092 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3412,(R Z7772 u119 119),Z3412,Z3412⟩⟩,⟨⟨Z651,Z5646,Z651,Z651⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R Z7227 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3660⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5843,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1931,(R (R (R Z6776 u11 11) u75 75) u122 122),Z1931,Z1931⟩,⟨(R (R u53 Z2705 53) u54 54),(R (R (R Z7352 u11 11) u75 75) u89 89),(R (R u53 Z2705 53) u54 54),(R (R u53 Z2705 53) u54 54)⟩,Z3886⟩⟩,⟨⟨⟨Z183,Z5138,Z183,Z183⟩,⟨Z1347,Z6132,Z1347,Z1347⟩,⟨Z2146,Z7001,Z2146,Z2146⟩,⟨Z3132,(R Z7635 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z475,Z5413,Z475,Z475⟩,⟨(R u96 Z1559 96),Z6362,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R Z7122 u89 89),Z2330,Z2330⟩,Z3456⟩,⟨⟨Z694,Z5706,Z694,Z694⟩,⟨Z1763,Z6604,Z1763,Z1763⟩,⟨(R u112 Z2474 112),Z7258,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3716⟩,⟨⟨(R u83 Z1024 83),Z5869,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1972,Z6822,Z1972,Z1972⟩,⟨(R u53 Z2790 53),(R (R Z7371 u11 11) u75 75),(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z4758⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5185,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1425 32),Z6180,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2186 u122 122),Z7046,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3207 u122 122),Z7661,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z500,Z5519,Z500,Z500⟩,⟨(R u96 Z1603 96),(R Z6452 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R Z7148 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3533⟩,⟨⟨(R Z745 u11 11),Z5745,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1832,(R (R Z6692 u119 119) u122 122),Z1832,Z1832⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R Z7304 u11 11) u75 75) u122 122),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3827⟩,⟨⟨(R Z1121 u54 54),(R (R Z5968 u11 11) u75 75),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2024 u119 119),(R Z6853 u122 122),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2958,(R (R (R Z7394 u11 11) u75 75) u119 119),Z2958,Z2958⟩,Z4904⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5260,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1483,(R (R Z6248 u11 11) u75 75),Z1483,Z1483⟩,⟨(R Z2239 u75 75),(R (R Z7067 u11 11) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3318,(R (R Z7714 u89 89) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z606,Z5601,Z606,Z606⟩,⟨(R u96 Z1645 96),(R Z6496 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),(R (R Z7179 u11 11) u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3614⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5786,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1866,Z6754,Z1866,Z1866⟩,⟨Z2670,(R (R Z7334 u11 11) u75 75),Z2670,Z2670⟩,Z3861⟩,⟨⟨(R u83 Z1185 83),(R Z6020 u122 122),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u112 Z2061 112),Z6907,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3029,(R Z7470 u119 119),Z3029,Z3029⟩,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5061,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1215 32),Z6036,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R Z6914 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,Z7503,Z3041,Z3041⟩⟩,⟨⟨(R u3 Z318 3),Z5265,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1500,(R (R Z6260 u11 11) u75 75),Z1500,Z1500⟩,⟨(R u48 Z2249 48),Z7074,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,Z7734,Z3333,Z3333⟩⟩,⟨⟨Z618,Z5624,Z618,Z618⟩,⟨(R u96 Z1650 96),(R Z6508 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7185 u11 11) u75 75) u122 122),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3619⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5815,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R Z6761 u122 122),Z1871,Z1871⟩,⟨(R Z2675 u115 115),(R (R (R Z7340 u11 11) u75 75) u122 122),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3868⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5100,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6092 u122 122),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2122,Z6949,Z2122,Z2122⟩,⟨(R u53 Z3107 53),(R Z7535 u119 119),(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z398,Z5363,Z398,Z398⟩,⟨(R u32 Z1532 32),Z6304,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z7110,Z2310,Z2310⟩,⟨Z3433,(R Z7779 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R Z665 u69 69),Z5658,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6569,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7234 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3677⟩,⟨⟨Z1004,Z5851,Z1004,Z1004⟩,⟨(R u118 Z1953 118),(R Z6789 u119 119),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2776 118),(R (R (R Z7358 u11 11) u75 75) u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4440⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5145,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1357 u89 89) u122 122),Z6146,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨Z2162,(R Z7012 u119 119),Z2162,Z2162⟩,⟨Z3150,Z7644,Z3150,Z3150⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5423,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),Z6374,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z7128,Z2338,Z2338⟩,Z3489⟩,⟨⟨Z706,Z5715,Z706,Z706⟩,⟨Z1796,Z6624,Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R (R Z7287 u119 119) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3759⟩,⟨⟨(R u53 Z1046 53),Z5879,(R u53 Z1046 53),(R u53 Z1046 53)⟩,⟨Z1993,(R Z6833 u89 89),Z1993,Z1993⟩,⟨(R u53 Z2801 53),(R (R Z7377 u11 11) u75 75),(R u53 Z2801 53),(R u53 Z2801 53)⟩,Z4779⟩⟩,⟨⟨⟨Z290,Z5203,Z290,Z290⟩,⟨(R u96 Z1440 96),Z6208,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2200,(R (R Z7054 u11 11) u75 75),Z2200,Z2200⟩,⟨(R Z3261 u119 119),(R Z7670 u122 122),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z506,Z5550,Z506,Z506⟩,⟨(R u96 Z1608 96),Z6460,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),Z7157,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3559⟩,⟨⟨(R Z772 u75 75),Z5751,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1846,Z6712,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7310 u11 11) u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3832⟩,⟨⟨(R u118 Z1128 118),Z5992,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z2029 u119 119),Z6861,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7407 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5065,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1221 32),Z6048,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,(R (R (R Z6921 u11 11) u75 75) u89 89),Z2083,Z2083⟩,⟨(R Z3050 u115 115),Z7511,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5280,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1508,(R (R Z6268 u11 11) u75 75),Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R Z7084 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3375,(R Z7745 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z634,Z5631,Z634,Z634⟩,⟨(R u96 Z1654 96),(R Z6528 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),Z7193,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3635⟩,⟨⟨Z927,Z5826,Z927,Z927⟩,⟨Z1899,(R (R (R Z6768 u11 11) u75 75) u89 89),Z1899,Z1899⟩,⟨(R Z2679 u115 115),(R (R (R Z7344 u11 11) u75 75) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3875⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5120,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1307,Z6102,Z1307,Z1307⟩,⟨Z2131,(R Z6971 u89 89),Z2131,Z2131⟩,⟨(R u53 Z3114 53),(R Z7543 u122 122),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨(R u65 Z437 65),Z5371,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1546 96),Z6328,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,(R Z7115 u122 122),Z2314,Z2314⟩,⟨Z3439,(R Z7799 u119 119),Z3439,Z3439⟩⟩,⟨⟨(R Z670 u69 69),Z5681,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1750,Z6576,Z1750,Z1750⟩,⟨(R u48 Z2465 48),(R Z7239 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3697⟩,⟨⟨(R u83 Z1016 83),Z5861,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,⟨(R u118 Z2780 118),(R (R Z7362 u11 11) u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4720⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5158,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1364,(R Z6160 u122 122),Z1364,Z1364⟩,⟨Z2169,(R Z7024 u122 122),Z2169,Z2169⟩,⟨(R Z3156 u117 117),(R Z7649 u122 122),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z489,Z5459,Z489,Z489⟩,⟨(R u32 Z1581 32),(R Z6388 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,Z7137,Z2342,Z2342⟩,Z3510⟩,⟨⟨Z719,Z5730,Z719,Z719⟩,⟨Z1818,(R Z6642 u122 122),Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R (R (R Z7296 u11 11) u75 75) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3763⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5951,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1999,Z6839,Z1999,Z1999⟩,⟨(R Z2866 u54 54),(R (R Z7382 u11 11) u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4848⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5230,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),Z6228,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2218,(R (R Z7059 u11 11) u75 75),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7682 u119 119) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z511,Z5578,Z511,Z511⟩,⟨(R u32 Z1632 32),Z6472,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R Z7169 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3572⟩,⟨⟨Z777,Z5767,Z777,Z777⟩,⟨Z1852,Z6724,Z1852,Z1852⟩,⟨Z2646,(R (R Z7314 u11 11) u75 75),Z2646,Z2646⟩,Z3849⟩,⟨⟨(R u118 Z1140 118),Z6000,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2041 48),(R (R Z6878 u119 119) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3006,Z7432,Z3006,Z3006⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5069,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1236 96),Z6064,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6925 u11 11) u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3067,Z7522,Z3067,Z3067⟩⟩,⟨⟨Z354,Z5303,Z354,Z354⟩,⟨(R Z1515 u89 89),(R (R (R Z6280 u11 11) u75 75) u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),Z7088,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R Z7767 u122 122),Z3395,Z3395⟩⟩,⟨⟨Z645,Z5637,Z645,Z645⟩,⟨(R u96 Z1658 96),Z6538,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z7208,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3644⟩,⟨⟨(R Z934 u81 81),Z5831,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6772 u11 11) u75 75),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u53 (R u49 Z2698 49) 53),(R (R (R (R Z7349 u11 11) u75 75) u89 89) u119 119),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z3879⟩⟩,⟨⟨⟨Z161,Z5127,Z161,Z161⟩,⟨Z1324,Z6114,Z1324,Z1324⟩,⟨Z2136,Z6992,Z2136,Z2136⟩,⟨Z3121,(R Z7563 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z459,Z5389,Z459,Z459⟩,⟨(R u96 Z1556 96),Z6356,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R Z7119 u89 89),Z2327,Z2327⟩,⟨Z3447,(R (R Z7827 u119 119) u122 122),Z3447,Z3447⟩⟩,⟨⟨Z678,Z5700,Z678,Z678⟩,⟨Z1760,Z6596,Z1760,Z1760⟩,⟨(R u48 Z2471 48),Z7248,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3706⟩,⟨⟨(R u83 Z1021 83),Z5866,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u118 Z1966 118),Z6819,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R (R Z7367 u11 11) u75 75) u122 122),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4751⟩⟩,⟨⟨⟨Z263,Z5173,Z263,Z263⟩,⟨(R u83 Z1404 83),(R (R Z6172 u11 11) u75 75),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2183 u122 122),(R Z7042 u89 89),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3182 u54 54),(R Z7656 u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z496,Z5508,Z496,Z496⟩,⟨(R u96 Z1600 96),Z6398,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z7142 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3521⟩,⟨⟨Z738,Z5736,Z738,Z738⟩,⟨Z1822,(R Z6660 u119 119),Z1822,Z1822⟩,⟨(R u113 Z2508 113),(R (R Z7300 u11 11) u75 75),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3800⟩,⟨⟨Z1100,Z5960,Z1100,Z1100⟩,⟨Z2014,Z6848,Z2014,Z2014⟩,⟨(R u113 Z2933 113),(R (R Z7387 u11 11) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4882⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5253,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1466,(R (R Z6238 u11 11) u75 75),Z1466,Z1466⟩,⟨Z2236,(R (R (R Z7064 u11 11) u75 75) u119 119),Z2236,Z2236⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7701 u89 89) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z590 u11 11),Z5585,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1642 32),Z6490,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),(R (R Z7176 u11 11) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3596⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5782,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1859,Z6739,Z1859,Z1859⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7319 u11 11) u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3857⟩,⟨⟨Z1164,(R Z6014 u119 119),Z1164,Z1164⟩,⟨(R u48 Z2048 48),(R Z6897 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7454,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5077,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),Z6076,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,(R (R Z6930 u11 11) u75 75),Z2113,Z2113⟩,⟨(R Z3101 u122 122),(R Z7528 u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z377,Z5309,Z377,Z377⟩,⟨(R u32 Z1521 32),(R (R Z6288 u11 11) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7094,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3417,(R Z7773 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z654,Z5647,Z654,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6556 u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),Z7228,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3668⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5844,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1942,(R (R Z6778 u11 11) u75 75),Z1942,Z1942⟩,⟨(R u118 Z2771 118),(R (R Z7353 u11 11) u75 75),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z4124⟩⟩,⟨⟨⟨Z184,Z5139,Z184,Z184⟩,⟨Z1350,Z6136,Z1350,Z1350⟩,⟨Z2150,Z7002,Z2150,Z2150⟩,⟨Z3137,(R Z7636 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z478,Z5414,Z478,Z478⟩,⟨(R u96 Z1560 96),Z6364,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R (R Z7124 u89 89) u119 119),Z2332,Z2332⟩,Z3460⟩,⟨⟨Z695,Z5707,Z695,Z695⟩,⟨Z1765,Z6606,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z7261 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3733⟩,⟨⟨(R u83 Z1025 83),Z5870,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1977,(R Z6826 u122 122),Z1977,Z1977⟩,⟨(R u53 Z2791 53),(R (R (R Z7373 u11 11) u75 75) u119 119),(R u53 Z2791 53),(R u53 Z2791 53)⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5186,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),(R Z6190 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2187 u122 122),(R Z7049 u119 119),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3222,(R Z7664 u122 122),Z3222,Z3222⟩⟩,⟨⟨Z501,Z5520,Z501,Z501⟩,⟨(R u96 Z1604 96),Z6454,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R Z7149 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3534⟩,⟨⟨(R Z746 u11 11),Z5746,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1834,(R Z6696 u119 119),Z1834,Z1834⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7305 u11 11) u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3828⟩,⟨⟨Z1122,Z5976,Z1122,Z1122⟩,⟨Z2025,Z6856,Z2025,Z2025⟩,⟨Z2959,(R (R (R Z7395 u11 11) u75 75) u122 122),Z2959,Z2959⟩,Z4910⟩⟩,⟨⟨⟨Z308,Z5261,Z308,Z308⟩,⟨Z1484,(R (R (R Z6250 u11 11) u75 75) u89 89),Z1484,Z1484⟩,⟨(R Z2240 u75 75),Z7068,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3324,(R (R Z7715 u89 89) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z611,Z5603,Z611,Z611⟩,⟨(R u96 Z1646 96),(R Z6498 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),(R (R Z7180 u11 11) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3615⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5787,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1867,Z6755,Z1867,Z1867⟩,⟨Z2671,(R (R Z7335 u11 11) u75 75),Z2671,Z2671⟩,Z3862⟩,⟨⟨(R u83 Z1186 83),Z6022,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u112 Z2064 112),Z6908,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3031,Z7473,Z3031,Z3031⟩,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z5062,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1216 32),(R (R Z6038 u11 11) u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z6915,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),Z7504,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z336,Z5266,Z336,Z336⟩,⟨Z1501,(R (R Z6262 u11 11) u75 75),Z1501,Z1501⟩,⟨(R u48 Z2254 48),(R Z7078 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R Z7737 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z621,Z5625,Z621,Z621⟩,⟨(R u96 Z1651 96),(R Z6512 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),(R (R Z7186 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5816,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u53 Z1874 53),(R (R Z6764 u11 11) u75 75),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2676 u115 115),(R (R Z7341 u11 11) u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3869⟩⟩,⟨⟨⟨Z141,Z5116,Z141,Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6096,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2125,Z6950,Z2125,Z2125⟩,⟨Z3108,(R Z7536 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z403,Z5368,Z403,Z403⟩,⟨(R u32 Z1533 32),(R Z6306 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2311,Z7111,Z2311,Z2311⟩,⟨Z3434,Z7780,Z3434,Z3434⟩⟩,⟨⟨(R Z666 u69 69),Z5661,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6570,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2460 48),(R Z7235 u122 122),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3679⟩,⟨⟨Z1005,Z5852,Z1005,Z1005⟩,⟨Z1954,Z6794,Z1954,Z1954⟩,⟨(R u118 Z2777 118),(R (R (R Z7359 u11 11) u75 75) u122 122),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z4444⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5146,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1358 u89 89) u122 122),Z6148,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2164,(R Z7018 u119 119),Z2164,Z2164⟩,⟨(R Z3152 u117 117),Z7645,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z485 u2 2),Z5427,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u32 Z1576 32),Z6376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,Z7129,Z2339,Z2339⟩,Z3493⟩,⟨⟨Z714,Z5716,Z714,Z714⟩,⟨(R (R Z1814 u67 67) u115 115),Z6628,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2480 112),(R Z7289 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3760⟩,⟨⟨(R u53 Z1051 53),Z5882,(R u53 Z1051 53),(R u53 Z1051 53)⟩,⟨Z1994,(R (R Z6835 u89 89) u119 119),Z1994,Z1994⟩,⟨(R u53 Z2802 53),(R (R (R Z7379 u11 11) u75 75) u119 119),(R u53 Z2802 53),(R u53 Z2802 53)⟩,Z4831⟩⟩,⟨⟨⟨Z291,Z5211,Z291,Z291⟩,⟨(R u96 Z1444 96),Z6212,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,(R (R Z7056 u11 11) u75 75),Z2203,Z2203⟩,⟨(R Z3262 u119 119),Z7671,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z507,Z5569,Z507,Z507⟩,⟨(R u32 Z1627 32),Z6464,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),(R Z7159 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3560⟩,⟨⟨(R Z773 u75 75),Z5752,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1847,(R (R Z6715 u11 11) u75 75),Z1847,Z1847⟩,⟨(R u113 Z2558 113),(R (R Z7311 u11 11) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3842⟩,⟨⟨Z1129,Z5994,Z1129,Z1129⟩,⟨(R u48 Z2032 48),Z6862,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7424,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5066,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1229 96),Z6054,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,(R (R Z6922 u11 11) u75 75),Z2084,Z2084⟩,⟨Z3052,(R Z7513 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5287,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1512,(R (R Z6270 u11 11) u75 75),Z1512,Z1512⟩,⟨(R u48 Z2261 48),Z7085,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3376,(R Z7750 u119 119),Z3376,Z3376⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5633,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),(R Z6530 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),(R Z7198 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3637⟩,⟨⟨(R Z931 u81 81),Z5827,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1919 u69 69),(R (R Z6769 u11 11) u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u53 (R u49 Z2692 49) 53),(R (R (R Z7345 u11 11) u75 75) u89 89),(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z3876⟩⟩,⟨⟨⟨Z158,Z5122,Z158,Z158⟩,⟨Z1315,Z6104,Z1315,Z1315⟩,⟨Z2133,Z6972,Z2133,Z2133⟩,⟨Z3115,(R Z7548 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z441 65),Z5372,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1547 96),(R Z6340 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z7116,Z2315,Z2315⟩,⟨Z3441,(R Z7804 u119 119),Z3441,Z3441⟩⟩,⟨⟨Z671,Z5684,Z671,Z671⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,⟨(R u48 Z2466 48),(R Z7241 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3701⟩,⟨⟨(R u83 Z1017 83),Z5862,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u118 Z1958 118),(R Z6802 u119 119),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7363 u11 11) u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z4732⟩⟩,⟨⟨⟨Z247,Z5160,Z247,Z247⟩,⟨Z1373,Z6164,Z1373,Z1373⟩,⟨Z2171,(R (R Z7037 u11 11) u75 75),Z2171,Z2171⟩,⟨(R Z3157 u117 117),Z7652,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z491,Z5484,Z491,Z491⟩,⟨(R u32 Z1582 32),(R Z6390 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z7138,Z2343,Z2343⟩,Z3512⟩,⟨⟨Z720,Z5731,Z720,Z720⟩,⟨Z1819,(R Z6644 u122 122),Z1819,Z1819⟩,⟨(R u112 Z2484 112),(R (R Z7297 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3764⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5954,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z2001,Z6840,Z2001,Z2001⟩,⟨(R u118 Z2879 118),(R (R (R Z7384 u11 11) u75 75) u119 119),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z4854⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5240,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1452 96),Z6232,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R (R Z7060 u11 11) u75 75),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7683 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z565,Z5579,Z565,Z565⟩,⟨(R u32 Z1633 32),(R Z6480 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R Z7171 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3578⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5768,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,Z6729,Z1853,Z1853⟩,⟨Z2647,(R (R (R Z7316 u11 11) u75 75) u119 119),Z2647,Z2647⟩,Z3852⟩,⟨⟨(R u118 Z1141 118),Z6002,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2044 48),(R Z6879 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,(R (R Z7440 u89 89) u119 119),Z3009,Z3009⟩,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1238 96),Z6066,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6926 u11 11) u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3077,Z7523,Z3077,Z3077⟩⟩,⟨⟨Z356,Z5304,Z356,Z356⟩,⟨(R Z1517 u89 89),(R (R (R Z6282 u11 11) u75 75) u122 122),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2279 112),Z7089,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,Z7769,Z3397,Z3397⟩⟩,⟨⟨Z648,Z5644,Z648,Z648⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2433 112),(R Z7211 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩,⟨⟨(R u83 Z967 83),Z5836,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1924,(R (R Z6773 u11 11) u75 75),Z1924,Z1924⟩,⟨(R u53 (R u49 Z2699 49) 53),(R (R (R (R Z7350 u11 11) u75 75) u89 89) u122 122),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z3880⟩⟩,⟨⟨⟨Z179,Z5133,Z179,Z179⟩,⟨Z1327,Z6116,Z1327,Z1327⟩,⟨Z2144,(R Z6997 u119 119),Z2144,Z2144⟩,⟨(R u53 Z3125 53),(R Z7633 u89 89),(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨Z471,Z5410,Z471,Z471⟩,⟨(R u96 Z1557 96),(R Z6358 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,(R Z7120 u89 89),Z2328,Z2328⟩,⟨Z3452,(R Z7829 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z679,Z5701,Z679,Z679⟩,⟨Z1761,Z6600,Z1761,Z1761⟩,⟨(R u112 Z2472 112),(R Z7253 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3708⟩,⟨⟨(R u83 Z1022 83),Z5867,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u118 Z1969 118),Z6820,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z7369 u11 11) u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z4755⟩⟩,⟨⟨⟨Z267,Z5183,Z267,Z267⟩,⟨(R (R Z1409 u75 75) u89 89),Z6174,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2184,Z7043,Z2184,Z2184⟩,⟨(R Z3184 u54 54),(R Z7657 u122 122),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z497,Z5514,Z497,Z497⟩,⟨(R u96 Z1601 96),Z6400,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z7145,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3525⟩,⟨⟨Z739,Z5743,Z739,Z739⟩,⟨Z1828,(R Z6664 u122 122),Z1828,Z1828⟩,⟨(R u113 Z2509 113),(R (R Z7301 u11 11) u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3808⟩,⟨⟨Z1101,Z5964,Z1101,Z1101⟩,⟨Z2016,Z6849,Z2016,Z2016⟩,⟨(R u113 Z2936 113),(R (R (R (R Z7392 u11 11) u75 75) u119 119) u122 122),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4900⟩⟩,⟨⟨⟨Z299,Z5258,Z299,Z299⟩,⟨Z1480,(R (R Z6245 u11 11) u75 75),Z1480,Z1480⟩,⟨(R Z2237 u75 75),(R (R (R Z7065 u11 11) u75 75) u122 122),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7702 u89 89) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z591,Z5586,Z591,Z591⟩,⟨(R u96 Z1643 96),Z6491,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7177 u11 11) u75 75) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3608⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5784,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1860,(R (R Z6748 u11 11) u75 75),Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7332 u11 11) u75 75) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3859⟩,⟨⟨(R u83 Z1175 83),(R Z6016 u119 119),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u48 Z2050 48),Z6900,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7458 u122 122),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5029⟩⟩⟩,⟨⟨⟨⟨Z87,Z5083,Z87,Z87⟩,⟨(R u96 Z1245 96),Z6078,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,(R (R Z6931 u11 11) u75 75),Z2116,Z2116⟩,⟨Z3103,Z7530,Z3103,Z3103⟩⟩,⟨⟨Z378,Z5312,Z378,Z378⟩,⟨(R u32 Z1522 32),(R (R Z6290 u11 11) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z7107 u89 89),Z2292,Z2292⟩,⟨Z3418,Z7774,Z3418,Z3418⟩⟩,⟨⟨Z656,Z5649,Z656,Z656⟩,⟨Z1712,(R Z6560 u122 122),Z1712,Z1712⟩,⟨(R u112 Z2437 112),Z7229,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3671⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5848,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1948 u54 54),Z6781,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2773 118),(R (R Z7354 u11 11) u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z4172⟩⟩,⟨⟨⟨Z185,Z5141,Z185,Z185⟩,⟨(R Z1354 u89 89),Z6140,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2153,(R Z7005 u119 119),Z2153,Z2153⟩,⟨Z3138,(R (R Z7639 u89 89) u119 119),Z3138,Z3138⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5415,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1561 96),Z6368,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,(R (R Z7125 u89 89) u122 122),Z2333,Z2333⟩,Z3463⟩,⟨⟨Z697,Z5712,Z697,Z697⟩,⟨Z1770,Z6608,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z7262 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3735⟩,⟨⟨Z1031,Z5871,Z1031,Z1031⟩,⟨Z1989,Z6828,Z1989,Z1989⟩,⟨Z2795,(R (R (R Z7374 u11 11) u75 75) u122 122),Z2795,Z2795⟩,Z4761⟩⟩,⟨⟨⟨Z287,Z5189,Z287,Z287⟩,⟨(R u32 Z1430 32),(R Z6192 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2188 u122 122),(R Z7050 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3234,Z7665,Z3234,Z3234⟩⟩,⟨⟨Z503,Z5537,Z503,Z503⟩,⟨(R u96 Z1605 96),Z6456,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z7151,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3553⟩,⟨⟨(R Z749 u11 11),Z5747,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1843,(R Z6700 u119 119),Z1843,Z1843⟩,⟨(R u113 Z2551 113),(R (R Z7306 u11 11) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩,⟨⟨(R u118 Z1125 118),Z5982,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2026 u119 119),Z6857,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2962,(R (R (R Z7396 u11 11) u75 75) u122 122),Z2962,Z2962⟩,Z4911⟩⟩,⟨⟨⟨Z309,Z5262,Z309,Z309⟩,⟨Z1485,(R (R (R Z6252 u11 11) u75 75) u89 89),Z1485,Z1485⟩,⟨(R Z2241 u75 75),Z7070,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3326,(R (R (R Z7727 u89 89) u119 119) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R Z614 u75 75),Z5610,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1647 96),(R Z6500 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),(R (R Z7181 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3616⟩,⟨⟨Z883,Z5788,Z883,Z883⟩,⟨Z1868,Z6756,Z1868,Z1868⟩,⟨Z2672,(R (R Z7336 u11 11) u75 75),Z2672,Z2672⟩,Z3863⟩,⟨⟨(R u83 Z1191 83),Z6026,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2065 112),Z6910,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3032,(R Z7475 u119 119),Z3032,Z3032⟩,Z5058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z5063,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u32 Z1218 32),(R (R Z6040 u11 11) u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R (R Z6917 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),Z7506,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z346,Z5267,Z346,Z346⟩,⟨Z1502,(R (R Z6264 u11 11) u75 75),Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z7081,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R Z7738 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z622,Z5628,Z622,Z622⟩,⟨(R u96 Z1652 96),(R (R Z6520 u89 89) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R (R Z7187 u11 11) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3632⟩,⟨⟨Z920,Z5823,Z920,Z920⟩,⟨(R u53 Z1879 53),(R (R Z6765 u11 11) u75 75),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2677 u115 115),(R (R Z7342 u11 11) u75 75),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3873⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5118,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6098,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2128,Z6952,Z2128,Z2128⟩,⟨Z3109,Z7540,Z3109,Z3109⟩⟩,⟨⟨Z404,Z5369,Z404,Z404⟩,⟨(R u32 Z1534 32),(R Z6308 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z7112,Z2312,Z2312⟩,⟨Z3436,(R (R Z7791 u119 119) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R Z668 u69 69),Z5662,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6571,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z7237,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3680⟩,⟨⟨(R Z1014 u19 19),Z5856,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1955,(R Z6795 u89 89),Z1955,Z1955⟩,⟨(R u118 Z2778 118),(R (R Z7360 u11 11) u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z4512⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5147,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1359 u122 122),(R Z6156 u119 119),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2166,Z7020,Z2166,Z2166⟩,⟨(R Z3153 u117 117),Z7646,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z486,Z5430,Z486,Z486⟩,⟨(R u32 Z1578 32),Z6380,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R Z7133 u119 119),Z2340,Z2340⟩,Z3495⟩,⟨⟨Z715,Z5720,Z715,Z715⟩,⟨(R (R Z1815 u67 67) u115 115),Z6632,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),(R (R Z7293 u11 11) u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3761⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z5942 u122 122),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1996,(R (R Z6836 u89 89) u122 122),Z1996,Z1996⟩,⟨Z2807,(R (R (R Z7380 u11 11) u75 75) u122 122),Z2807,Z2807⟩,Z4834⟩⟩,⟨⟨⟨Z292,Z5217,Z292,Z292⟩,⟨(R u96 Z1445 96),(R Z6220 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u11 11),(R (R (R Z7057 u11 11) u75 75) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3264,(R Z7674 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z508,Z5570,Z508,Z508⟩,⟨(R u32 Z1628 32),Z6468,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),(R (R Z7167 u119 119) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3561⟩,⟨⟨Z774,Z5760,Z774,Z774⟩,⟨Z1848,Z6719,Z1848,Z1848⟩,⟨Z2628,(R (R Z7312 u11 11) u75 75),Z2628,Z2628⟩,Z3847⟩,⟨⟨(R u118 Z1130 118),Z5996,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2035 48),(R Z6865 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,Z7428,Z2999,Z2999⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1232 96),(R Z6058 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6923 u11 11) u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3054,(R (R Z7518 u89 89) u119 119),Z3054,Z3054⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5293,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1513 u89 89),(R (R Z6272 u11 11) u75 75),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2269 112),Z7086,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,(R (R Z7763 u119 119) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5635,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),(R Z6532 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z7205,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3639⟩,⟨⟨(R Z932 u81 81),Z5829,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z6770 u11 11) u75 75),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u53 (R u49 Z2693 49) 53),(R (R (R Z7346 u11 11) u75 75) u89 89),(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z3877⟩⟩,⟨⟨⟨Z159,Z5123,Z159,Z159⟩,⟨Z1316,(R (R Z6106 u11 11) u75 75),Z1316,Z1316⟩,⟨Z2134,Z6973,Z2134,Z2134⟩,⟨(R u53 Z3119 53),(R Z7549 u122 122),(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨(R u65 Z450 65),Z5380,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1548 96),Z6348,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,Z7117,Z2319,Z2319⟩,⟨Z3445,(R Z7805 u122 122),Z3445,Z3445⟩⟩,⟨⟨Z676,Z5692,Z676,Z676⟩,⟨Z1753,(R Z6588 u119 119),Z1753,Z1753⟩,⟨(R u48 Z2468 48),(R (R Z7244 u89 89) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3703⟩,⟨⟨(R u83 Z1018 83),Z5864,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1959,Z6805,Z1959,Z1959⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7364 u11 11) u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z4741⟩⟩,⟨⟨⟨Z261,Z5165,Z261,Z261⟩,⟨(R (R Z1385 u11 11) u19 19),Z6168,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨Z2177,Z7039,Z2177,Z2177⟩,⟨Z3158,Z7653,Z3158,Z3158⟩⟩,⟨⟨Z492,Z5487,Z492,Z492⟩,⟨Z1598,(R Z6392 u122 122),Z1598,Z1598⟩,⟨Z2344,Z7139,Z2344,Z2344⟩,Z3514⟩,⟨⟨Z721,Z5733,Z721,Z721⟩,⟨Z1820,Z6648,Z1820,Z1820⟩,⟨(R u112 Z2485 112),(R (R Z7298 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3794⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5956,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z2004,Z6841,Z2004,Z2004⟩,⟨(R Z2891 u119 119),(R (R (R Z7385 u11 11) u75 75) u122 122),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z4861⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5242,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1456 96),(R (R Z6234 u11 11) u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R (R Z7061 u11 11) u75 75),Z2226,Z2226⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7690 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z586 u11 11),Z5580,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1634 32),(R Z6484 u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),(R (R Z7173 u11 11) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3589⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5778,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1854,(R (R Z6732 u11 11) u75 75),Z1854,Z1854⟩,⟨Z2648,(R (R (R Z7317 u11 11) u75 75) u122 122),Z2648,Z2648⟩,Z3854⟩,⟨⟨Z1142,Z6004,Z1142,Z1142⟩,⟨(R u48 Z2045 48),(R Z6880 u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z7444,Z3018,Z3018⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1241 96),Z6068,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R (R (R Z6928 u11 11) u75 75) u119 119),Z2110,Z2110⟩,⟨Z3078,Z7524,Z3078,Z3078⟩⟩,⟨⟨Z363,Z5305,Z363,Z363⟩,⟨(R Z1518 u89 89),(R (R (R Z6284 u11 11) u75 75) u122 122),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2280 112),(R Z7091 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,Z7770,Z3399,Z3399⟩⟩,⟨⟨Z650,Z5645,Z650,Z650⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6544,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R Z7212 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3658⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5837,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1929,(R (R (R Z6775 u11 11) u75 75) u119 119),Z1929,Z1929⟩,⟨(R u53 (R u49 Z2700 49) 53),(R (R (R Z7351 u11 11) u75 75) u89 89),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z3881⟩⟩,⟨⟨⟨Z180,Z5137,Z180,Z180⟩,⟨Z1333,Z6130,Z1333,Z1333⟩,⟨Z2145,(R Z6998 u122 122),Z2145,Z2145⟩,⟨(R Z3128 u57 57),(R Z7634 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z472,Z5411,Z472,Z472⟩,⟨(R u96 Z1558 96),(R Z6360 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R Z7121 u89 89),Z2329,Z2329⟩,Z3455⟩,⟨⟨Z680,Z5704,Z680,Z680⟩,⟨Z1762,Z6602,Z1762,Z1762⟩,⟨(R u112 Z2473 112),Z7257,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3710⟩,⟨⟨(R u83 Z1023 83),Z5868,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u118 Z1970 118),Z6821,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u53 Z2789 53),(R (R Z7370 u11 11) u75 75),(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5184,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1419 32),Z6178,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2185 u122 122),Z7044,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u118 Z3192 118),Z7660,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z498,Z5518,Z498,Z498⟩,⟨(R u96 Z1602 96),(R Z6450 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z7146,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3528⟩,⟨⟨Z740,Z5744,Z740,Z740⟩,⟨Z1830,Z6672,Z1830,Z1830⟩,⟨(R u113 Z2518 113),(R (R (R Z7303 u11 11) u75 75) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3823⟩,⟨⟨(R Z1119 u54 54),(R (R Z5966 u11 11) u75 75),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2018,(R Z6852 u119 119),Z2018,Z2018⟩,⟨(R (R Z2942 u89 89) u122 122),(R (R (R Z7393 u11 11) u75 75) u119 119),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩,Z4903⟩⟩,⟨⟨⟨Z300,Z5259,Z300,Z300⟩,⟨Z1482,(R (R Z6246 u11 11) u75 75),Z1482,Z1482⟩,⟨(R Z2238 u75 75),(R (R Z7066 u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7708 u89 89) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z605,Z5597,Z605,Z605⟩,⟨(R u96 Z1644 96),Z6492,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),(R (R Z7178 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3613⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5785,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1865,Z6752,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7333 u11 11) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3860⟩,⟨⟨(R u83 Z1180 83),(R Z6018 u122 122),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2058 112),(R (R Z6901 u11 11) u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3026,Z7462,Z3026,Z3026⟩,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5091,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1247 96),Z6080,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2119,(R Z6935 u89 89),Z2119,Z2119⟩,⟨(R Z3104 u122 122),Z7531,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z379,Z5349,Z379,Z379⟩,⟨(R u32 Z1523 32),(R (R Z6292 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z7108,Z2295,Z2295⟩,⟨Z3420,Z7776,Z3420,Z3420⟩⟩,⟨⟨Z660,Z5651,Z660,Z660⟩,⟨(R (R Z1733 u33 33) u50 50),Z6564,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z7230,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3672⟩,⟨⟨Z989,Z5849,Z989,Z989⟩,⟨(R Z1950 u54 54),(R Z6782 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2774 118),(R (R Z7355 u11 11) u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4212⟩⟩,⟨⟨⟨Z186,Z5143,Z186,Z186⟩,⟨(R (R Z1355 u89 89) u122 122),Z6142,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2156,(R Z7006 u122 122),Z2156,Z2156⟩,⟨Z3141,(R (R Z7640 u89 89) u122 122),Z3141,Z3141⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5416,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1573 32),Z6370,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R Z7126 u89 89),Z2334,Z2334⟩,Z3465⟩,⟨⟨Z702,Z5713,Z702,Z702⟩,⟨(R u3 Z1774 3),(R Z6616 u119 119),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2477 112),(R Z7274 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3756⟩,⟨⟨Z1041,Z5872,Z1041,Z1041⟩,⟨Z1990,(R Z6829 u89 89),Z1990,Z1990⟩,⟨Z2796,(R (R Z7375 u11 11) u75 75),Z2796,Z2796⟩,Z4763⟩⟩,⟨⟨⟨Z288,Z5192,Z288,Z288⟩,⟨(R u32 Z1431 32),Z6204,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z7052,Z2189,Z2189⟩,⟨Z3235,Z7667,Z3235,Z3235⟩⟩,⟨⟨Z504,Z5543,Z504,Z504⟩,⟨(R u96 Z1606 96),Z6458,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R Z7154 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3555⟩,⟨⟨Z764,Z5748,Z764,Z764⟩,⟨Z1844,(R Z6704 u122 122),Z1844,Z1844⟩,⟨(R u113 Z2552 113),(R (R Z7308 u11 11) u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩,⟨⟨Z1126,Z5984,Z1126,Z1126⟩,⟨(R Z2027 u119 119),(R Z6859 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2965,Z7401,Z2965,Z2965⟩,Z4916⟩⟩,⟨⟨⟨Z310,Z5263,Z310,Z310⟩,⟨Z1486,(R (R Z6254 u11 11) u75 75),Z1486,Z1486⟩,⟨(R u48 Z2247 48),(R Z7071 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3328,(R (R Z7729 u89 89) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z616 u75 75),Z5614,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1648 96),(R Z6504 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),(R (R Z7182 u11 11) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3617⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5801,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1869,Z6757,Z1869,Z1869⟩,⟨Z2673,(R (R Z7337 u11 11) u75 75),Z2673,Z2673⟩,Z3864⟩,⟨⟨(R Z1198 u119 119),Z6030,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2067 112),Z6911,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3035,(R (R Z7483 u119 119) u122 122),Z3035,Z3035⟩,Z5059⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26321 ok26321)
