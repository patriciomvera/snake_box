import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s19834 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9150548930943806783542) (lf 1138823) (lf 1138823)) (node (lf 12550856885) (lf 1157559258209747018) (lf 12550856885) (lf 12550856885)) (lf 121510733439179) (lf 3391797)) (node (node (lf 113811198697611) (lf 9150548944137946316878) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058205) (lf 91264028819468) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 3277175)) (node (node (lf 981886983952621706) (lf 141300800765964) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1044953874766045320) (lf 134153707094086) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 2007157) (lf 8043699236229295472668)) (node (node (lf 6789194545579406164104) (lf 1157536165243994138) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1728595) (lf 139105067180253) (lf 1116985075021316136))) (node (node (node (lf 13355835527) (lf 9298077849736501100602) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 9126903816) (lf 65424767508519) (lf 65424767508519)) (lf 8389369947) (lf 3211591)) (node (node (lf 936845490254913678) (lf 9150666042126304673878) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819226783) (lf 7305604285601620901902) (lf 12819226783) (lf 12819226783)) (lf 7315742795) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 1157536164438687758) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928820162635) (lf 8560027925209495666714) (lf 59928820162635) (lf 59928820162635)) (lf 66528440148023) (lf 7895990176750040891422)) (node (node (lf 1053944579064430763) (lf 1044925282161328164) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1098999269854716114) (lf 2105593) (lf 9150503889449974857772))) (node (node (node (lf 110511187435657) (lf 8855355999663247949896) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639513) (lf 7748380183268449107976) (lf 8120639513) (lf 8120639513)) (lf 6376054815) (lf 3391829)) (node (node (lf 118208171532423) (lf 141300800765985) (lf 118208171532423) (lf 118208171532423)) (node (lf 5704884293) (lf 10335322138) (lf 5704884293) (lf 5704884293)) (lf 68727060930637) (lf 6862972500923845558288)) (node (node (lf 12081004709) (lf 2105412) (lf 12081004709) (lf 12081004709)) (node (lf 44535523139655) (lf 891802890871013412) (lf 44535523139655) (lf 44535523139655)) (lf 113643749955257345633878072) (lf 7379481348182792060968)) (node (node (lf 130304812884133) (lf 1157562554328760358) (lf 130304812884133) (lf 130304812884133)) (lf 135804116164807) (lf 3457297) (lf 8855274920576303972398))) (node (node (node (lf 42333143965709) (lf 9298276015816687157320) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845889723) (lf 14093533196) (lf 16845889723) (lf 16845889723)) (lf 9445732885817342951584) (lf 3342691)) (node (node (lf 50029859676187) (lf 1157560353292206088) (lf 50029859676187) (lf 50029859676187)) (node (lf 8486466157489704943750) (lf 11409063978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131957100691630) (lf 6715371531134182948888)) (node (node (lf 57727649128485) (lf 1157552657650221078) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465225) (lf 1098987168514752580) (lf 5436465225) (lf 5436465225)) (lf 13946297033705294348346) (lf 9150485872852442087464)) (node (node (lf 7010555477762724118670) (lf 141302814277700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16711885015) (lf 3490079) (lf 918833288486420532)))) (node (node (node (node (lf 106505) (lf 9150666024534118629430) (lf 106505) (lf 106505)) (node (lf 1523894) (lf 1157554860700041298) (lf 1523894) (lf 1523894)) (lf 138003676356819) (lf 3391803)) (node (node (lf 7600842263877932630150) (lf 9298140911126400680014) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228341807) (lf 127550328700940) (lf 4228341807) (lf 4228341807)) (lf 66527500509225) (lf 3424633)) (node (node (lf 990895282853224602) (lf 141303082745868) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1486246157188956235) (lf 129756465823826) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1675407239156768852) (lf 8855419025868775440412)) (node (node (lf 1400875) (lf 1157559254988521498) (lf 1400875) (lf 1400875)) (lf 185823505596499) (lf 9445872513899808129212) (lf 8043564137036567134252))) (node (node (node (lf 7305658333200028598407) (lf 8855401027962940342330) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639143) (lf 639585918440816648) (lf 12416639143) (lf 12416639143)) (lf 14832853205) (lf 3195211)) (node (node (lf 30238650343447) (lf 1117010363788755030) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 7305649321597894688782) (lf 1564849) (lf 1564849)) (lf 7181262891) (lf 1117024662070427760)) (node (node (lf 270353) (lf 1157560353694859278) (lf 270353) (lf 270353)) (node (lf 59928551710733) (lf 891797393312874522) (lf 59928551710733) (lf 59928551710733)) (lf 1684412239320891446) (lf 9150485867354883948574)) (node (node (lf 1417261) (lf 1125990077601628196) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 3318163) (lf 8855364991469339918380))) (node (node (node (lf 900803498022609030) (lf 7896134315027861192776) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16711622839) (lf 8560235080896750436360) (lf 16711622839) (lf 16711622839)) (lf 14967038159) (lf 3375457)) (node (node (lf 963870386419859607) (lf 17248092168) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 179225630408775) (lf 137449289236506) (lf 179225630408775) (lf 179225630408775)) (lf 13429788193594314408012) (lf 7527109330774125920272)) (node (node (lf 161631833489447) (lf 17248911468) (lf 161631833489447) (lf 161631833489447)) (node (lf 52232104534031) (lf 891803990382641190) (lf 52232104534031) (lf 52232104534031)) (lf 9445854496202495295672) (lf 7600878305864728363048)) (node (node (lf 1062952877965025444) (lf 1157540564364312618) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 8191327264458147414166) (lf 3293463) (lf 9298077843139431333934))) (node (node (node (lf 42334217805837) (lf 8855401037858544992332) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845856923) (lf 16509747212) (lf 16845856923) (lf 16845856923)) (lf 1925315) (lf 3244397)) (node (node (lf 1270064576834289691) (lf 2105356) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 40136939708425) (lf 127554758180906) (lf 40136939708425) (lf 40136939708425)) (lf 128658297176238) (lf 9298239960631389061144)) (node (node (lf 97318121824421) (lf 738675003700289562) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448785) (lf 1098989367538040900) (lf 5436448785) (lf 5436448785)) (lf 138555311341786) (lf 7896134297435675148328)) (node (node (lf 3288702993) (lf 141304022384708) (lf 3288702993) (lf 3288702993)) (lf 14564368537) (lf 3162407) (lf 1135006070600597556)))) (node (node (node (node (lf 565261) (lf 1116992771602710582) (lf 565261) (lf 565261)) (node (lf 11363716799950966136868) (lf 1157559260223012968) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 138003407790235) (lf 3375425)) (node (node (lf 1187857) (lf 1135020364251758670) (lf 1187857) (lf 1187857)) (node (lf 8523341879) (lf 90169483231246) (lf 8523341879) (lf 8523341879)) (lf 1621361843598065704) (lf 3187075)) (node (node (lf 17044242358287) (lf 17248141326) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410282221707) (lf 7305649325995941199894) (lf 120410282221707) (lf 120410282221707)) (lf 138555110105300) (lf 1134992876461064220)) (node (node (lf 1342130966160048171) (lf 1157518573728776228) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 119861130453186) (lf 14093889002893577273406) (lf 819749698637578284))) (node (node (node (lf 40133852274697) (lf 9298140900131284402234) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282290327) (lf 115457848393736) (lf 12282290327) (lf 12282290327)) (lf 14832804045) (lf 3490125)) (node (node (lf 1252047979033067543) (lf 1080983765792981082) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105521) (lf 1098956382189158414) (lf 2105521) (lf 2105521)) (lf 15906726059) (lf 8043483056850111528976)) (node (node (lf 1319057) (lf 11007172644) (lf 1319057) (lf 1319057)) (node (lf 130306155323595) (lf 1098962979258925082) (lf 130306155323595) (lf 130306155323595)) (lf 136356019617974) (lf 8855419026968287068190)) (node (node (lf 59927477723179) (lf 141298384797734) (lf 59927477723179) (lf 59927477723179)) (lf 65426781003847) (lf 3482023) (lf 9298140892434703007788))) (node (node (node (lf 10403045515) (lf 8855401035659521736776) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 10066509836) (lf 1531963) (lf 1531963)) (lf 1827033) (lf 3490145)) (node (node (lf 84628054252200188107210760) (lf 1157518571849728008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113812943986823) (lf 115459727441956) (lf 113812943986823) (lf 113812943986823)) (lf 139104396091565) (lf 8043699229632225706000)) (node (node (lf 100617059360903) (lf 1157509776696098838) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858267791) (lf 909820588183814186) (lf 114912858267791) (lf 114912858267791)) (lf 69827377979451) (lf 819747499614322728)) (node (node (lf 25841409253391) (lf 1157560355573907498) (lf 25841409253391) (lf 25841409253391)) (lf 9076798001593970114710) (lf 3473689) (lf 8855419035764380090414))) (node (node (node (lf 1215997190170869775) (lf 9298140910026889052236) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8389107765) (lf 747682203089190924) (lf 8389107765) (lf 8389107765)) (lf 15638257863) (lf 3457393)) (node (node (lf 120409073885339) (lf 90162369667084) (lf 120409073885339) (lf 120409073885339)) (node (lf 57730333745221) (lf 13288128580) (lf 57730333745221) (lf 57730333745221)) (lf 13577380161132188991536) (lf 774704906270769180)) (node (node (lf 128104984289447) (lf 1157516374034399258) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448525) (lf 1126015363751493700) (lf 14027448525) (lf 14027448525)) (lf 138004414546106) (lf 9150548923247225389096)) (node (node (lf 7583703057) (lf 1157552660871446598) (lf 7583703057) (lf 7583703057)) (lf 51133398278219) (lf 3424553) (lf 9298077847537477845046)))) (node (node (node (node (lf 11208302727) (lf 8855337977568157040698) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 1157560360003092588) (lf 134702591025317) (lf 134702591025317)) (lf 9224371956933029609626) (lf 3522881)) (node (node (lf 82209907429036952849072136) (lf 8855419057754612645974) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325103) (lf 6051207674188580175886) (lf 12819325103) (lf 12819325103)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 87421577519247) (lf 1157516373229092878) (lf 87421577519247) (lf 87421577519247)) (node (lf 8634004080183119200394) (lf 1107967979624628246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1135043461982617780) (lf 7895963155152276619294)) (node (node (lf 96218878664843) (lf 1157533966891794468) (lf 96218878664843) (lf 96218878664843)) (lf 12544308438262711230546) (lf 1056893) (lf 7527172396562072010796))) (node (node (node (lf 92919001325703) (lf 1080966173606936634) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825655861) (lf 6125057697579801018376) (lf 3825655861) (lf 3825655861)) (lf 6376087639) (lf 3227987)) (node (node (lf 118208171548823) (lf 1117024657439916144) (lf 118208171548823) (lf 118208171548823)) (node (lf 1663171) (lf 115458787917846) (lf 1663171) (lf 1663171)) (lf 16846250187) (lf 9150341744470226436112)) (node (node (lf 99517413531813) (lf 17248370730) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062970472298815690) (lf 747687702660694052) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 66528440295513) (lf 1134993975972691998)) (node (node (lf 97318390292645) (lf 1157552658723962918) (lf 97318390292645) (lf 97318390292645)) (lf 103366625961301253300994070) (lf 3211535) (lf 9298276000423524368428))) (node (node (node (lf 13624369291) (lf 8855419050058031251528) (lf 13624369291) (lf 13624369291)) (node (lf 16845873339) (lf 11408850956) (lf 16845873339) (lf 16845873339)) (lf 2105565) (lf 3195235)) (node (node (lf 7969822190145161576584) (lf 1157540562082611208) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8486466157489772093634) (lf 115459861659686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1135039063399170220) (lf 9298239956233342550032)) (node (node (lf 1384489) (lf 1157533965952270358) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 9224281857446180896810) (lf 14966972615) (lf 14966972615)) (lf 69827243630683) (lf 7527172394363048755240)) (node (node (lf 12819226795) (lf 108860308766788) (lf 12819226795) (lf 12819226795)) (lf 8120901705) (lf 3391773) (lf 1080959576537169966))) (node (node (node (lf 113809185431691) (lf 9298276018015710412876) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685107381) (lf 747687700647411724) (lf 12685107381) (lf 12685107381)) (lf 1892519) (lf 3277173)) (node (node (lf 837756402579759242) (lf 141298653020172) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 128106595147913) (lf 15838576708) (lf 128106595147913) (lf 128106595147913)) (lf 16175177961) (lf 7527109337371195686940)) (node (node (lf 128104984289445) (lf 891797393312587802) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027432137) (lf 9002956974950468698186) (lf 14027432137) (lf 14027432137)) (lf 68727732019261) (lf 9298140890235679752232)) (node (node (lf 11879686313) (lf 1157562556476244038) (lf 11879686313) (lf 11879686313)) (lf 67626072694859) (lf 3260715) (lf 9150512902146787754038))))) (node (node (node (node (node (lf 1597575) (lf 9298122883533751631926) (lf 1597575) (lf 1597575)) (node (lf 12483739828) (lf 1157560357721391178) (lf 12483739828) (lf 12483739828)) (lf 138003542139091) (lf 3424565)) (node (node (lf 113810124955783) (lf 9298122896727891165262) (lf 113810124955783) (lf 113810124955783)) (node (lf 16980091061) (lf 945847186716147724) (lf 16980091061) (lf 16980091061)) (lf 66528037642313) (lf 3309943)) (node (node (lf 10478164998020239958042) (lf 115459526115340) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663051) (lf 115462277578826) (lf 1663051) (lf 1663051)) (lf 68727597867093) (lf 918820094346887196)) (node (node (lf 8560118009301034123428) (lf 1157540563290570778) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 50033618231379) (lf 139104664527037) (lf 1134999473530830888))) (node (node (node (lf 11208417415) (lf 7896134307331279798330) (lf 11208417415) (lf 11208417415)) (node (lf 65425170161703) (lf 747672307484426248) (lf 65425170161703) (lf 65425170161703)) (lf 8389369941) (lf 3260743)) (node (node (lf 7674638256168252850312) (lf 9298239994716249522262) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 516153) (lf 8559982882616152113166) (lf 516153) (lf 516153)) (lf 7315742763) (lf 3408255)) (node (node (lf 270367) (lf 1157552657113350158) (lf 270367) (lf 270367)) (node (lf 59928551710789) (lf 7305658335394219212826) (lf 59928551710789) (lf 59928551710789)) (lf 69826975031351) (lf 7896026205547059920926)) (node (node (lf 1053937981860438154) (lf 1157552658589745188) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 134154915848402) (lf 2105585) (lf 9298077842039919706156))) (node (node (node (lf 110512261177481) (lf 9150503904843137646664) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639157) (lf 945830694041976840) (lf 12416639157) (lf 12416639157)) (lf 8523604047) (lf 3424597)) (node (node (lf 118209782210711) (lf 141303082745889) (lf 118209782210711) (lf 118209782210711)) (node (lf 1459212463857270853) (lf 111061009776666) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 68727060930605) (lf 7896026197850478526480)) (node (node (lf 1368103) (lf 17248632906) (lf 1368103) (lf 1368103)) (node (lf 44535523139599) (lf 945846087204765732) (lf 44535523139599) (lf 44535523139599)) (lf 9445854497302812360888) (lf 8855220874082240544808)) (node (node (lf 846773498580123812) (lf 141298653233194) (lf 846773498580123812) (lf 846773498580123812)) (lf 118211661586583) (lf 3490065) (lf 9297996778346138517550))) (node (node (node (lf 42334217707533) (lf 1117002667207360584) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001528610971) (lf 15570108428) (lf 138001528610971) (lf 138001528610971)) (lf 2900074) (lf 3211625)) (node (node (lf 50031738724379) (lf 1157562552315494408) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 108863060230186) (lf 1646665) (lf 1646665)) (lf 1080992568866095278) (lf 7527046284777389129752)) (node (node (lf 57728185999397) (lf 1157554856673509398) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965263) (lf 945866977925742660) (lf 7583965263) (lf 7583965263)) (lf 13946306040904549089338) (lf 9298059825442386935848)) (node (node (lf 3288719401) (lf 141303082745924) (lf 3288719401) (lf 3288719401)) (lf 14564384921) (lf 3522847) (lf 8855419039062914973748)))) (node (node (node (node (lf 303113) (lf 9298239977124063477814) (lf 303113) (lf 303113)) (node (lf 1482805) (lf 1157560358258262098) (lf 1482805) (lf 1482805)) (lf 138003407855819) (lf 3440955)) (node (node (lf 7600842271574581174410) (lf 9150666037728258162766) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8523341883) (lf 134148203773964) (lf 8523341883) (lf 8523341883)) (lf 1621361844068098120) (lf 3449251)) (node (node (lf 990895282853224602) (lf 141303619682316) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1486246157188972619) (lf 135254024044626) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1675407239156768820) (lf 981870489130188828)) (node (node (lf 32438747504683) (lf 1157560354500165658) (lf 32438747504683) (lf 32438747504683)) (lf 120410953392339) (lf 9445872510601273245884) (lf 8855220876281263800364))) (node (node (node (lf 1122313) (lf 9298122885732774887482) (lf 1122313) (lf 1122313)) (node (lf 12819292327) (lf 7748272096877392019464) (lf 12819292327) (lf 12819292327)) (lf 14832853197) (lf 3244363)) (node (node (lf 47830836387863) (lf 1135024762298269782) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105535) (lf 891790796243107854) (lf 2105535) (lf 2105535)) (lf 1941739) (lf 1135039060579942512)) (node (node (lf 1319071) (lf 1157562552718147598) (lf 1319071) (lf 1319071)) (node (lf 44535388872717) (lf 909811792090791962) (lf 44535388872717) (lf 44535388872717)) (lf 1684415537855774774) (lf 7600977379558972555294)) (node (node (lf 59926672416811) (lf 1157562554194542628) (lf 59926672416811) (lf 59926672416811)) (lf 65426915254355) (lf 3350935) (lf 9298086849239174463532))) (node (node (node (lf 900812294115631238) (lf 8855365006862502707272) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12416622761) (lf 9529573388) (lf 12416622761) (lf 12416622761)) (lf 14967038111) (lf 3408225)) (node (node (lf 963870386017198214) (lf 1157507576733286408) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 179226167279687) (lf 91270471270436) (lf 179226167279687) (lf 179226167279687)) (lf 13429788193594314407980) (lf 8043618164838932889616)) (node (node (lf 161631833538599) (lf 17248977012) (lf 161631833538599) (lf 161631833538599)) (node (lf 12322848423588720623686) (lf 945847186716393510) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 2056315) (lf 7896026211044618059816)) (node (node (lf 1433647) (lf 1157552658992398378) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 3326231) (lf 8855401021365870575662))) (node (node (node (lf 1171471) (lf 9298122895628379537484) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 16778215436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15705358530) (lf 3285391)) (node (node (lf 102815008792731) (lf 141297310679052) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729796874311) (lf 129753781469226) (lf 57729796874311) (lf 57729796874311)) (lf 1974385) (lf 1080947481909264408)) (node (node (lf 101716168335525) (lf 738675009941438490) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965257) (lf 1126010965704917060) (lf 7583965257) (lf 7583965257)) (lf 138555311341754) (lf 8855364989270316662824)) (node (node (lf 7583703085) (lf 1157536168196784198) (lf 7583703085) (lf 7583703085)) (lf 16711885001) (lf 3211559) (lf 8855337975369133785142)))) (node (node (node (node (lf 565285) (lf 1135007170112225334) (lf 565285) (lf 565285)) (node (lf 12416622757) (lf 1157560359734657128) (lf 12416622757) (lf 12416622757)) (lf 9224371956933029675210) (lf 3408193)) (node (node (lf 9346855575561) (lf 9298140914424935563348) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 9530015758) (lf 8523341871) (lf 8523341871)) (lf 128108608430249) (lf 3219847)) (node (node (lf 52228882915351) (lf 1157507577135939598) (lf 52228882915351) (lf 52228882915351)) (node (lf 129206375243915) (lf 8560027923010472411158) (lf 129206375243915) (lf 129206375243915)) (lf 138555110105268) (lf 6346436652957855711262)) (node (node (lf 1342130966965354539) (lf 141298250580004) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 1744981) (lf 14093889002893308837950) (lf 7527109346167288709164))) (node (node (node (lf 40134926082057) (lf 981886981804605498) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577388711) (lf 6051207670890045292552) (lf 16577388711) (lf 16577388711)) (lf 16980353237) (lf 3359055)) (node (node (lf 1252047979033116695) (lf 9298276025712291807322) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 2105505) (lf 1107963581578117134) (lf 2105505) (lf 2105505)) (lf 2056427) (lf 702640715162943504)) (node (node (lf 1351717) (lf 11140382753) (lf 1351717) (lf 1351717)) (node (lf 1062970472298815690) (lf 1125984577425801242) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 136356019486902) (lf 981871588641816606)) (node (node (lf 59926403964941) (lf 1157533967026012198) (lf 59926403964941) (lf 59926403964941)) (lf 47834326425623) (lf 3514795) (lf 9150666019036560490540))) (node (node (node (lf 11476787339) (lf 9150548940839411433544) (lf 11476787339) (lf 11476787339)) (node (lf 67623924883483) (lf 10334978060) (lf 67623924883483) (lf 67623924883483)) (lf 2105567) (lf 3514795)) (node (node (lf 10330573028833030774792) (lf 141296371531784) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 127008023060679) (lf 127554355527716) (lf 127008023060679) (lf 127008023060679)) (lf 1135039063399416012) (lf 918813497277120528)) (node (node (lf 1035923583082487942) (lf 1157516373765963798) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198023) (lf 1125993373518823466) (lf 13893198023) (lf 13893198023)) (lf 68727732002907) (lf 7379535391378320605224)) (node (node (lf 11879702699) (lf 1157562554597195818) (lf 11879702699) (lf 11879702699)) (lf 5973401673) (lf 3490073) (lf 9298140893534214635566))) (node (node (node (lf 1216014783430656015) (lf 9150666036628746534988) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094009373) (lf 84666958954508) (lf 4094009373) (lf 4094009373)) (lf 15638257831) (lf 3482023)) (node (node (lf 102815008776331) (lf 90168610816012) (lf 102815008776331) (lf 102815008776331)) (node (lf 57729259970569) (lf 13556596804) (lf 57729259970569) (lf 57729259970569)) (lf 13577380161132188794928) (lf 6862972507520915324956)) (node (node (lf 128105521160359) (lf 1157518573057687578) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027448521) (lf 1126029657402867780) (lf 14027448521) (lf 14027448521)) (lf 2072701) (lf 963862687690440744)) (node (node (lf 11879702701) (lf 1157554859894734918) (lf 11879702701) (lf 11879702701)) (lf 51133398212635) (lf 3506473) (lf 918834387998048310)))) (node (node (node (node (lf 13355786375) (lf 9150485882748046737466) (lf 13355786375) (lf 13355786375)) (node (lf 134702859460773) (lf 1157562559026380908) (lf 134702859460773) (lf 134702859460773)) (lf 9224362949183415074970) (lf 3178821)) (node (node (lf 82209907429036952849055752) (lf 9150566962934502342742) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325087) (lf 675618013994729486) (lf 12819325087) (lf 12819325087)) (lf 1117024664621220008) (lf 3441021)) (node (node (lf 105014032031887) (lf 1157518572252381198) (lf 105014032031887) (lf 105014032031887)) (node (lf 8634058123378647646346) (lf 8560181045397803286550) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023543) (lf 9150341752166807830558)) (node (node (lf 129205167038635) (lf 1157536165915082788) (lf 129205167038635) (lf 129205167038635)) (lf 12544308438262711230532) (lf 1056889) (lf 7600977387255553949740))) (node (node (node (lf 110511187370119) (lf 9298276008120105762874) (lf 110511187370119) (lf 110511187370119)) (node (lf 8120639543) (lf 738665110243147784) (lf 8120639543) (lf 8120639543)) (lf 6376087631) (lf 3277139)) (node (node (lf 118207768879239) (lf 1135039055949430896) (lf 118207768879239) (lf 118207768879239)) (node (lf 1728707) (lf 134150485868566) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 7527046280379342618640)) (node (node (lf 98967590600869) (lf 557089) (lf 98967590600869) (lf 98967590600869)) (node (lf 129757137707210) (lf 7305658340891777351716) (lf 129757137707210) (lf 129757137707210)) (lf 66528440295481) (lf 6420241649148895789096)) (node (node (lf 103915460059301) (lf 1157554857747251238) (lf 103915460059301) (lf 103915460059301)) (lf 119311441748167) (lf 3293455) (lf 1135001672554086444))) (node (node (node (lf 13624500363) (lf 9150566955237920948296) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393243) (lf 557068) (lf 138001394393243) (lf 138001394393243)) (lf 1777873) (lf 3228003)) (node (node (lf 972878685320454280) (lf 1157552656710696968) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 7896134315035445444742) (lf 127554489745446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15772278959) (lf 1080943083862753296)) (node (node (lf 22542605918217) (lf 945844442500841494) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439662223) (lf 8707809052178392956970) (lf 122609439662223) (lf 122609439662223)) (lf 69827243630651) (lf 7600959370658021179432)) (node (node (lf 11745452175) (lf 141300532297796) (lf 11745452175) (lf 11745452175)) (lf 8120901657) (lf 3490077) (lf 1116988373556199470))) (node (node (node (lf 113809185431687) (lf 1117004866230616140) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107373) (lf 90164517175308) (lf 12685107373) (lf 12685107373)) (lf 16577781959) (lf 3309941)) (node (node (lf 981871590655615114) (lf 10805084172) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1044953874766045382) (lf 16375513156) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16175177937) (lf 8043618171436002656284)) (node (node (lf 101716168319113) (lf 891801247240732698) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174948553) (lf 9076743951245441122378) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672658288700) (lf 9298239969427482083368)) (node (node (lf 11879686289) (lf 1157540566511796298) (lf 11879686289) (lf 11879686289)) (lf 50033349713947) (lf 3309867) (lf 954863185017077814))))) (node (node (node (node (node (lf 1597579) (lf 8855419040162426601526) (lf 1597579) (lf 1597579)) (node (lf 1491124) (lf 1157562556744679498) (lf 1491124) (lf 1491124)) (lf 121510733439131) (lf 3506487)) (node (node (lf 113811198697607) (lf 963883578411368526) (lf 113811198697607) (lf 113811198697607)) (node (lf 16980091053) (lf 111055641018380) (lf 16980091053) (lf 16980091053)) (lf 66528037642281) (lf 3342711)) (node (node (lf 85837127663781805736280076) (lf 141301337702412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081294923) (lf 129755928952906) (lf 50033081294923) (lf 50033081294923)) (lf 68727597867061) (lf 8043708243428550230044)) (node (node (lf 8560118009301034123400) (lf 1157552657918656538) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 185823237144659) (lf 9445872513900345131196) (lf 6862972516317008347180))) (node (node (node (lf 13355901063) (lf 8855392020763685584954) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 74771354189832) (lf 65424633159703) (lf 65424633159703)) (lf 8389369933) (lf 3293511)) (node (node (lf 936845490254913672) (lf 1080981566769725526) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 499745) (lf 9002704740385986658318) (lf 499745) (lf 499745)) (lf 8255266891) (lf 3506559)) (node (node (lf 270365) (lf 1157554856136638478) (lf 270365) (lf 270365)) (node (lf 42336231399437) (lf 8560036932408750424090) (lf 42336231399437) (lf 42336231399437)) (lf 1684415537923154006) (lf 9150404802561591132190)) (node (node (lf 1053944578930204810) (lf 1157554857613033508) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 134155184283858) (lf 3219847) (lf 918828890439909420))) (node (node (node (lf 110512261243017) (lf 9298077857433082495048) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639145) (lf 7748524298456525225992) (lf 12416639145) (lf 12416639145)) (lf 8523603999) (lf 3473751)) (node (node (lf 118209782145159) (lf 141296371073032) (lf 118209782145159) (lf 118209782145159)) (node (lf 47834058006599) (lf 129752707727386) (lf 47834058006599) (lf 47834058006599)) (lf 62129722466349) (lf 9150404794865009737744)) (node (node (lf 30239724216359) (lf 17248698450) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104534087) (lf 1044925280483311652) (lf 52232104534087) (lf 52232104534087)) (lf 9445854497302812229816) (lf 9150368779262130241576)) (node (node (lf 8707709976289488486564) (lf 1157533967294447658) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 135804116164759) (lf 3211543) (lf 8855337970971087274030))) (node (node (node (lf 5167620109) (lf 1135017065716875336) (lf 5167620109) (lf 5167620109)) (node (lf 12550758555) (lf 15838576652) (lf 12550758555) (lf 12550758555)) (lf 1925351) (lf 3342697)) (node (node (lf 50031738740763) (lf 141296773742604) (lf 50031738740763) (lf 50031738740763)) (node (lf 48933166964805) (lf 111062083518506) (lf 48933166964805) (lf 48933166964805)) (lf 131957100495022) (lf 819738703521300504)) (node (node (lf 57727112224777) (lf 1157560354231730198) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 1044946171204288580) (lf 5436465169) (lf 5436465169)) (lf 139105067032763) (lf 900812292907139112)) (node (node (lf 3288719377) (lf 141303619682372) (lf 3288719377) (lf 3288719377)) (lf 14564368585) (lf 3178789) (lf 9298140896832749518900)))) (node (node (node (node (lf 565257) (lf 1080963974583681078) (lf 565257) (lf 565257)) (node (lf 11363716799950966136868) (lf 1157562557281550418) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 120410684874907) (lf 3506491)) (node (node (lf 7600842271574581174406) (lf 1080977168723214414) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228309039) (lf 945864778902454284) (lf 4228309039) (lf 4228309039)) (lf 1621361844068098088) (lf 3473785)) (node (node (lf 120958896832669) (lf 141303753916428) (lf 120958896832669) (lf 120958896832669)) (node (lf 120410416455883) (lf 134156257230956) (lf 120410416455883) (lf 120410416455883)) (lf 1675405039931916340) (lf 9298239962830412316700)) (node (node (lf 1342104577880981547) (lf 1157562553523453978) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 117661972979906) (lf 69827243728991) (lf 9297942734051098345516))) (node (node (node (lf 2751602697) (lf 963872583295090746) (lf 2751602697) (lf 2751602697)) (node (lf 12819292311) (lf 90169080578056) (lf 12819292311) (lf 12819292311)) (lf 16980353243) (lf 3293515)) (node (node (lf 47832447000599) (lf 9150666044325327929434) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105533) (lf 945833992576860174) (lf 2105533) (lf 2105533)) (lf 16846266603) (lf 131954482593904)) (node (node (lf 1319069) (lf 17248206870) (lf 1319069) (lf 1319069)) (node (lf 59928551661581) (lf 945840589646626842) (lf 59928551661581) (lf 59928551661581)) (lf 135805189939383) (lf 8043699237328807100446)) (node (node (lf 24741897609229) (lf 765703206922960934) (lf 24741897609229) (lf 24741897609229)) (lf 65426915254343) (lf 3416479) (lf 927836089694666796))) (node (node (node (lf 900812294652502150) (lf 9150512912042392404040) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12416622745) (lf 747675606019325964) (lf 12416622745) (lf 12416622745)) (lf 106390194915959185433296928) (lf 3440993)) (node (node (lf 963870386419851398) (lf 1157515273314795528) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 179226167328839) (lf 11006410788) (lf 179226167328839) (lf 179226167328839)) (lf 13429734148749316948012) (lf 7896107262643771342864)) (node (node (lf 100617059377319) (lf 17248993398) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423588720590862) (lf 8707755006783841157158) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 69827377979499) (lf 8855256902879259574312)) (node (node (lf 26941189349415) (lf 1157554858015686698) (lf 26941189349415) (lf 26941189349415)) (lf 9076770979996205891734) (lf 3408153) (lf 9150548926545760272430))) (node (node (node (lf 25840603766799) (lf 8855419052257054507084) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 891795194289242124) (lf 4094124085) (lf 4094124085)) (lf 1908967) (lf 3408241)) (node (node (lf 102814874558603) (lf 88521021014028) (lf 102814874558603) (lf 102814874558603)) (node (lf 57730333745223) (lf 134151828045866) (lf 57730333745223) (lf 57730333745223)) (lf 62129722695761) (lf 1134990677437808664)) (node (node (lf 92919941079177) (lf 1157515274522755098) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416017) (lf 1044950569250865220) (lf 5436416017) (lf 5436416017)) (lf 138555311210682) (lf 9150512894450206359592)) (node (node (lf 3288670225) (lf 1157540566243360838) (lf 3288670225) (lf 3288670225)) (lf 14564270233) (lf 3309863) (lf 9150485880549023481910)))) (node (node (node (node (lf 9597689991) (lf 7527172404258653405242) (lf 9597689991) (lf 9597689991)) (node (lf 12685058213) (lf 1157562558757945448) (lf 12685058213) (lf 12685058213)) (lf 8191345281055680184474) (lf 3473729)) (node (node (lf 44531361882121) (lf 1080980467258097748) (lf 44531361882121) (lf 44531361882121)) (node (lf 8523341855) (lf 108861181181966) (lf 8523341855) (lf 8523341855)) (lf 1117024664621465800) (lf 3244411)) (node (node (lf 86441664369572614550798358) (lf 1157509776159227918) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 120410416439435) (lf 891795194289618966) (lf 120410416439435) (lf 120410416439435)) (lf 136355885252788) (lf 6715371534432717832222)) (node (node (lf 1342130966965370923) (lf 891802890870751265) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 48933972369477) (lf 2105473) (lf 8043618180232095678508))) (node (node (node (lf 84122371432583) (lf 9150666026733141884986) (lf 84122371432583) (lf 84122371432583)) (node (lf 16577388695) (lf 7305586267904576503816) (lf 16577388695) (lf 16577388695)) (lf 14832803997) (lf 3457359)) (node (node (lf 87421443301511) (lf 1135026961321525338) (lf 87421443301511) (lf 87421443301511)) (node (lf 9445588753034933305504) (lf 10066886678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1925323) (lf 6346436645261274316816)) (node (node (lf 29140078370853) (lf 11141390374) (lf 29140078370853) (lf 29140078370853)) (node (lf 120960239378634) (lf 8560181047596826542106) (lf 120960239378634) (lf 120960239378634)) (lf 135805122822326) (lf 9298239963929923944478)) (node (node (lf 59926403915789) (lf 1157536166049300518) (lf 59926403915789) (lf 59926403915789)) (lf 65426781003799) (lf 3547567) (lf 9298239971626505338924))) (node (node (node (lf 13624270987) (lf 9298122893429356281928) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751533025091610) (lf 11006148620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1810649) (lf 3539297)) (node (node (lf 828750302635278472) (lf 1157533965012746248) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 118210990497927) (lf 11140628518) (lf 118210990497927) (lf 118210990497927)) (lf 1135039063399415980) (lf 8043744265628499492880)) (node (node (lf 1035927981128999046) (lf 1157518572789252118) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113813078204559) (lf 7748542331546732412970) (lf 113813078204559) (lf 113813078204559)) (lf 68727732002875) (lf 8855274917277769089064)) (node (node (lf 11879702695) (lf 108856349327393) (lf 11879702695) (lf 11879702695)) (lf 8120901719) (lf 3244315) (lf 9150666020136072118318))) (node (node (node (lf 1216014783430770703) (lf 9298239989218691383372) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107757) (lf 891797393312530444) (lf 8389107757) (lf 8389107757)) (lf 2023655) (lf 3506545)) (node (node (lf 120407194820747) (lf 141298250317836) (lf 120407194820747) (lf 120407194820747)) (node (lf 114912455614601) (lf 14093533252) (lf 114912455614601) (lf 114912455614601)) (lf 13577380161131920359472) (lf 8043564128240474112028)) (node (node (lf 128104447402121) (lf 84666959011866) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948559) (lf 8560235117180634153034) (lf 16174948559) (lf 16174948559)) (lf 68727732084845) (lf 8855419032465845207080)) (node (node (lf 11879702697) (lf 1157559257941311558) (lf 11879702697) (lf 11879702697)) (lf 52232909905995) (lf 3195179) (lf 7896134305132256542774)))) (node (node (node (node (lf 10134610055) (lf 7600977394952135344186) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675520925860) (lf 1157560360539963508) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 9224371956382669815962) (lf 3293509)) (node (node (lf 97316511015049) (lf 9298140915524447191126) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292335) (lf 6051225688587089690638) (lf 12819292335) (lf 12819292335)) (lf 1925227) (lf 3506557)) (node (node (lf 8191210140627843104918) (lf 141296774184974) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634058124478159274122) (lf 738675005847797786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69827109511255) (lf 6420241643651337650206)) (node (node (lf 102816082649227) (lf 1157540563961659428) (lf 102816082649227) (lf 102816082649227)) (lf 1098999269854716114) (lf 1056881) (lf 8043699245025388494892))) (node (node (node (lf 110512261111943) (lf 1135009369135480890) (lf 110512261111943) (lf 110512261111943)) (node (lf 8120639541) (lf 7305649318299359805448) (lf 8120639541) (lf 8120639541)) (lf 8523604059) (lf 3293523)) (node (node (lf 118209782161559) (lf 1135043453995942008) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412161093) (lf 91269800181786) (lf 46734412161093) (lf 46734412161093)) (lf 15772246187) (lf 8043555114444149587984)) (node (node (lf 11544101029) (lf 1318980) (lf 11544101029) (lf 11544101029)) (node (lf 129757137731789) (lf 7748380198661611896868) (lf 129757137731789) (lf 129757137731789)) (lf 113643749955258445950812216) (lf 6862963506918730334248)) (node (node (lf 130303739125925) (lf 1157559255793827878) (lf 130303739125925) (lf 130303739125925)) (lf 135804250415303) (lf 3408145) (lf 7896026214343152943150))) (node (node (node (lf 909820593553129611) (lf 9298239987019668127816) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12819325099) (lf 13288128524) (lf 12819325099) (lf 12819325099)) (lf 2105561) (lf 3260771)) (node (node (lf 1269787) (lf 1157554855733985288) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 129753513033766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15503843503) (lf 1134986279391297552)) (node (node (lf 57727112241189) (lf 1157540563022135318) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165199) (lf 9224434979833511772202) (lf 13893165199) (lf 13893165199)) (lf 69827243499579) (lf 7896107275837910876200)) (node (node (lf 12819226791) (lf 141300800766020) (lf 12819226791) (lf 12819226791)) (lf 14564384981) (lf 3359007) (lf 819754096684089396))) (node (node (node (lf 96217938911371) (lf 1135019264740130892) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091067) (lf 891802890870751244) (lf 16980091067) (lf 16980091067)) (lf 16577781927) (lf 3211639)) (node (node (lf 981886983952629915) (lf 17247535116) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 972891882211819656) (lf 16509747268) (lf 972891882211819656) (lf 972891882211819656)) (lf 16175145137) (lf 837755301054070812)) (node (node (lf 128105521160357) (lf 891797397272313882) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027399313) (lf 9224434997425697816650) (lf 14027399313) (lf 14027399313)) (lf 114852675792886373586534460) (lf 1080956278002286632)) (node (node (lf 16174686377) (lf 1157552661139882058) (lf 16174686377) (lf 16174686377)) (lf 67626072694811) (lf 3326251) (lf 8043744286519220420662))))) (node (node (node (node (node (lf 13020250246) (lf 981884782781349942) (lf 13020250246) (lf 13020250246)) (node (lf 1523892) (lf 1157552661676752978) (lf 1523892) (lf 1523892)) (lf 122610245066955) (lf 3359035)) (node (node (lf 7600770206283894702214) (lf 8855419053356566134862) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228341815) (lf 115454224400396) (lf 4228341815) (lf 4228341815)) (lf 62129453998121) (lf 3408249)) (node (node (lf 10478164998020239958028) (lf 141302814277644) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486246156383649867) (lf 137452510462026) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 66528305913909) (lf 8855401011470265925660)) (node (node (lf 8560118009301034107016) (lf 1157554856941944858) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 185823505580115) (lf 9445872513900345000124) (lf 7527055302971760164908))) (node (node (node (lf 13356032135) (lf 8043744288718243676218) (lf 13356032135) (lf 13356032135)) (node (lf 11437260579666835849238) (lf 6051171642093026263048) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8389369885) (lf 3342663)) (node (node (lf 1237015) (lf 9298276023513268551766) (lf 1237015) (lf 1237015)) (node (lf 96718788214909369626001440) (lf 738668408778031118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8255266859) (lf 107214598553654)) (node (node (lf 270361) (lf 1157559254183215118) (lf 270361) (lf 270361)) (node (lf 59929625469003) (lf 8707610884998695272474) (lf 59929625469003) (lf 59929625469003)) (lf 1684415537923153974) (lf 837756400565698590)) (node (node (lf 1053944579064422538) (lf 1157560355171254308) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 134155184308437) (lf 3252619) (lf 8043708252224643252268))) (node (node (node (lf 756688309946753158) (lf 918844283602698312) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12416639129) (lf 9002902895471056437256) (lf 12416639129) (lf 12416639129)) (lf 14967070927) (lf 3318163)) (node (node (lf 963857191877664902) (lf 1157503178686709768) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1468220762757857351) (lf 134150754304026) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 68726792233005) (lf 819734305474789392)) (node (node (lf 161631296618535) (lf 17248878696) (lf 161631296618535) (lf 161631296618535)) (node (lf 43435743043599) (lf 8560181053094384680996) (lf 43435743043599) (lf 43435743043599)) (lf 9445854497302006923448) (lf 7379517376979811090472)) (node (node (lf 1062952877965025450) (lf 1157536166317735978) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 9076798002144061571270) (lf 3277079) (lf 9150485876150976970798))) (node (node (node (lf 5167751181) (lf 8043708269816829296716) (lf 5167751181) (lf 5167751181)) (node (lf 16845856939) (lf 16375513100) (lf 16845856939) (lf 16845856939)) (lf 1892547) (lf 3178861)) (node (node (lf 1270064576834273307) (lf 1318924) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 57729259987013) (lf 115460130095146) (lf 57729259987013) (lf 57729259987013)) (lf 131956832059566) (lf 918817895323631640)) (node (node (lf 89464347826477860678565896) (lf 1157562553255018518) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448841) (lf 1062960569982206020) (lf 5436448841) (lf 5436448841)) (lf 138004481663163) (lf 918826691416653864)) (node (node (lf 7583703087) (lf 141303753916484) (lf 7583703087) (lf 7583703087)) (lf 16711885013) (lf 3195173) (lf 1080962875072053300)))) (node (node (node (node (lf 303117) (lf 9298276005921082507318) (lf 303117) (lf 303117)) (node (lf 1387172460931514421) (lf 1157554862176436328) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 138003407855771) (lf 3350935)) (node (node (lf 7600842271574514024582) (lf 1117005965742243918) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228309023) (lf 1062964968028782604) (lf 4228309023) (lf 4228309023)) (lf 1621357445551554600) (lf 3506553)) (node (node (lf 1302559) (lf 141304022384652) (lf 1302559) (lf 1302559)) (node (lf 113813212455051) (lf 738672806824542230) (lf 113813212455051) (lf 113813212455051)) (lf 1675407238955171892) (lf 1080949680932519964)) (node (node (lf 10994736881380318609451) (lf 1157516374705487908) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 119860996235458) (lf 69827243728959) (lf 7896026213243641315372))) (node (node (node (lf 22541666230281) (lf 8855419042361449857082) (lf 22541666230281) (lf 22541666230281)) (node (lf 16577454263) (lf 9127362568) (lf 16577454263) (lf 16577454263)) (lf 14832853149) (lf 3342667)) (node (node (lf 47832447049751) (lf 9298239996915272777818) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105529) (lf 1044913185855406094) (lf 2105529) (lf 2105529)) (lf 15906726091) (lf 138551552360572)) (node (node (lf 1319065) (lf 17248239642) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114897932) (lf 1062934181703090202) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136356019618006) (lf 8043744273325080887326)) (node (node (lf 59926403964965) (lf 1157518573862993958) (lf 59926403964965) (lf 59926403964965)) (lf 65427317907539) (lf 3449251) (lf 8855419034664868462636))) (node (node (node (lf 900812294652559497) (lf 8043744296414825070664) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16711622825) (lf 945833992576417804) (lf 16711622825) (lf 16711622825)) (lf 1827037) (lf 3473761)) (node (node (lf 10330573028833030774806) (lf 1157516372826439688) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 118211393167559) (lf 108862657576996) (lf 118211393167559) (lf 118211393167559)) (lf 13429788191944845393964) (lf 9150485859658302554128)) (node (node (lf 96218610196615) (lf 17249026170) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027448519) (lf 9003074048749571244070) (lf 14027448519) (lf 14027448519)) (lf 69827377979483) (lf 9150404808059149271080)) (node (node (lf 34637770743847) (lf 1157559256062263338) (lf 34637770743847) (lf 34637770743847)) (lf 9076798002144061472918) (lf 3424537) (lf 963865986225324078))) (node (node (node (lf 43432789811215) (lf 9150566957436944203852) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107771) (lf 738675003700232204) (lf 8389107771) (lf 8389107771)) (lf 16577798375) (lf 3441009)) (node (node (lf 120407060603019) (lf 141297579147276) (lf 120407060603019) (lf 120407060603019)) (node (lf 57729259986953) (lf 135251339690026) (lf 57729259986953) (lf 57729259986953)) (lf 62129722695729) (lf 711654511487467548)) (node (node (lf 128104447402149) (lf 747682203089248282) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965201) (lf 1062964968028782660) (lf 7583965201) (lf 7583965201)) (lf 1135045110511911098) (lf 8855401018067335692328)) (node (node (lf 7583703081) (lf 1044943976006484038) (lf 7583703081) (lf 7583703081)) (lf 1794139) (lf 3326247) (lf 900819989488533558)))) (node (node (node (node (lf 10134560903) (lf 7896107285733515526202) (lf 10134560903) (lf 10134560903)) (node (lf 16443154597) (lf 1157559260491448428) (lf 16443154597) (lf 16443154597)) (lf 9224371956933029675162) (lf 3506497)) (node (node (lf 82209907429036952849072140) (lf 1135023662786642004) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 134149948997646) (lf 12819325111) (lf 12819325111)) (lf 1117024664621465768) (lf 3391869)) (node (node (lf 86441664369572614550798350) (lf 1157515273717448718) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8043708269824413548682) (lf 909809593067536406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 138554908508340) (lf 7379454321087469649950)) (node (node (lf 102816082665643) (lf 891802894830452772) (lf 102816082665643) (lf 102816082665643)) (lf 64327135158341) (lf 1056895) (lf 9297996777246626889772))) (node (node (node (lf 110510650499207) (lf 9298239979323086733370) (lf 110510650499207) (lf 110510650499207)) (node (lf 9076653869361651826838) (lf 7305604282303086018568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980353229) (lf 3195219)) (node (node (lf 100615985504407) (lf 9298276037806919712880) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630403) (lf 108861718052886) (lf 1630403) (lf 1630403)) (lf 1925291) (lf 7895963147455695224848)) (node (node (lf 1315079681447624741) (lf 17248337958) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 129756332400842) (lf 9002902905366661087258) (lf 129756332400842) (lf 129756332400842)) (lf 66528440393833) (lf 1080950780444147742)) (node (node (lf 90673421238059478307602444) (lf 1157540564095877158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426780905495) (lf 3383707) (lf 1080958477025542188))) (node (node (node (lf 11476885643) (lf 963880279876485192) (lf 11476885643) (lf 11476885643)) (node (lf 12685107355) (lf 11140382732) (lf 12685107355) (lf 12685107355)) (lf 1810641) (lf 3162467)) (node (node (lf 972878685320454294) (lf 1157536164036034568) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 118211393151111) (lf 108862791794726) (lf 118211393151111) (lf 118211393151111)) (lf 1080994218401956012) (lf 9298140877041540218896)) (node (node (lf 1035927981531652230) (lf 891801246972297238) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893197967) (lf 8707773023381373927466) (lf 13893197967) (lf 13893197967)) (lf 68727731871803) (lf 9150422822457658785832)) (node (node (lf 11745452199) (lf 108862456250436) (lf 11745452199) (lf 11745452199)) (lf 8120901717) (lf 3293467) (lf 9298239972726016966702))) (node (node (node (lf 96216999387275) (lf 1080976069211586636) (lf 96216999387275) (lf 96216999387275)) (node (lf 8389107741) (lf 1044919782924828684) (lf 8389107741) (lf 8389107741)) (lf 1892551) (lf 3178869)) (node (node (lf 120409073901723) (lf 141298384551948) (lf 120409073901723) (lf 120409073901723)) (node (lf 119310502125705) (lf 15570108484) (lf 119310502125705) (lf 119310502125705)) (lf 111225898279994892218925104) (lf 819740902544556060)) (node (node (lf 97318121808009) (lf 141297579491354) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448465) (lf 8707809069770579001418) (lf 14027448465) (lf 14027448465)) (lf 68727732019293) (lf 9150566937645734903848)) (node (node (lf 11879702673) (lf 1157560357452955718) (lf 11879702673) (lf 11879702673)) (lf 67626341195851) (lf 3244331) (lf 8855364996966898057270)))) (node (node (node (node (lf 11208351879) (lf 8855355991966666555450) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 1157562559697469558) (lf 1499191) (lf 1499191)) (lf 6241869901) (lf 3162439)) (node (node (lf 114908697059465) (lf 981902374967394390) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292319) (lf 693632412504244238) (lf 12819292319) (lf 12819292319)) (lf 8255283307) (lf 3359103)) (node (node (lf 8191210140627843104910) (lf 1157533965415399438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 7305649328194964455450) (lf 1679437) (lf 1679437)) (lf 69827109511223) (lf 7527046288075924013086)) (node (node (lf 837765199746654346) (lf 1044925280483049505) (lf 837765199746654346) (lf 837765199746654346)) (lf 120960776315090) (lf 2105597) (lf 8855355984270085161004))) (node (node (node (lf 92919001391241) (lf 8043699260418551283784) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639529) (lf 747672309497905160) (lf 8120639529) (lf 8120639529)) (lf 6376087583) (lf 3342675)) (node (node (lf 100615985488007) (lf 17247535137) (lf 100615985488007) (lf 100615985488007)) (node (lf 5704851525) (lf 93468823470106) (lf 5704851525) (lf 5704851525)) (lf 1941613) (lf 774698309201002512)) (node (node (lf 12080971941) (lf 1056836) (lf 12080971941) (lf 12080971941)) (node (lf 1695823) (lf 8707610890496253411364) (lf 1695823) (lf 1695823)) (lf 113643749955258445145505848) (lf 9297933724652820332584)) (node (node (lf 130304007577765) (lf 1157560355305472038) (lf 130304007577765) (lf 130304007577765)) (lf 122609976631495) (lf 3440913) (lf 9150404811357684154414))) (node (node (node (lf 24740957921293) (lf 1080973870188331080) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325083) (lf 13556596748) (lf 12819325083) (lf 12819325083)) (lf 2105553) (lf 3309923)) (node (node (lf 32437673631771) (lf 1157559253780561928) (lf 32437673631771) (lf 32437673631771)) (node (lf 8486466154191170060422) (lf 137450094542886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131957100691662) (lf 6198817661073102192664)) (node (node (lf 57727112241161) (lf 1044923634303172630) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 945864778902454340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 67627146502203) (lf 8043681228427855724584)) (node (node (lf 11745419407) (lf 141301337702468) (lf 11745419407) (lf 11745419407)) (lf 14564384969) (lf 3473695) (lf 7527172400960118521908))) (node (node (node (lf 113810124955787) (lf 8043744299713359953998) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058221) (lf 945846087204503564) (lf 12685058221) (lf 12685058221)) (lf 15503777959) (lf 3252619)) (node (node (lf 981886983818403978) (lf 141300532297740) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8560262142083443769480) (lf 16778215492) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445818463007429755056) (lf 7600977378459460927516)) (node (node (lf 128104447385737) (lf 1157533966220705818) (lf 128104447385737) (lf 128104447385737)) (lf 16174948497) (lf 139105067245805) (lf 9298275998224501112872)) (node (node (lf 16174686353) (lf 1157554860163170378) (lf 16174686353) (lf 16174686353)) (lf 67626072629275) (lf 3506477) (lf 8855401025763917086774))))))
set_option maxRecDepth 524288 in
private def p19834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82262cc5a30b4221bc26088ac98af01440804c558b46167c25584d298a7167c259856a98a311dc61f4c4f8b4211d42974c4d9796052a625c59f0ad2103c0424bef8bde2fbc1654c4985620aac013802103c1311e15882ab004600740f045a7832217dc2d3865b188531160288006988712a4231429b83522e1a08fc5a30b3e12c426940f3853603cc08f4c4183f204e40c044398b360f5421c844c987f0adc170437986f20bf2610c453184130f61b98c2305f930ee1558453023d30e6096810c8bff11342ff839a85030a0461bc12d086a043261ac1f3038d13fe31082ca86f7168c1bd84fe986723ec47e82b4986310c419a4c2f8b4613fa616c30d06bd30ae25b84e09853184c1534b8788c62e1c0c84c27842a0ad260fcc1f054d309614f829b0411308e15b82d1000d30861af84b509c119462da86548c6311342ec86990c9517fe32586990c8116de2d9865108990cbe22686490b6e1a7c2c941b784ea06da014c2d1005106de21284c7036e0cbc2ff86530c61307e30886a10d3d171634985c4983b1a643004c1b830a009c17f4c19842a05024d5c1f904fe04e40e149a9935226ac15a4c17825e303422e82b48c071a2c30140d5825e035249bc4ad08d524d649a8937056926b64d689af05693056013800695d712a42508aea982712a40c94bb389520c1c5d981929823128c0c94c0f896611e42354c0d825e036231ccbdd0c71302e23b846a981312dc2354c07896a0ae44b94c05857212f418e4c0388ea14d2600c4b508d5181e350860697f712dc13381a697ef12cc2354bbb856e0b622c9c5970b25262634c85d88c2b167427a82a70ce219cc30a49778b321674265467b8cfe1a52319c6a10c6518f612882088b530e1c31e850f0b5219ea4b9c47508d5199e3488666916b085c101483d97660c223aacbcb028d1d4e32c84628b8f19ac2e3463f8b3e1e2c3e4462b87fa2f822afc45f05660ac405040e98b3e03a42aa855b0abe22d22a9c5a30b421d5c3a984830ea903a62cf80e91066154c41e40e98ab2153441840858286168c2cf845908a60ac415584b30ad215ac13380e909be13840f08081010a0d5c20a85d58576001a2d2c6470c4903a6259859f0ad6099c128847508ee11b45fb80e912e626142ea85a502b205744b68bbb027917564c2898b0b3e15ac13389730ad2168c2d0845f08ba114c15882ad0952128c4c08987081613544c183c705f625dc0e183b105ce2edc42985371311169623a80e913162fdc259859f0ad2168c2ea89810816260c1d8863f0bea16942f58621028e18ac166463f88ea03a44c584b30b3e15a42ea89810816260c5fb83b10ad6099c4b9825107de168c49c891506ae13940e581470b5717bc1c485ab0c7d24e60e881948bab03a4259859f0ad6099c4b982510ad20fbc2d189390ba92fe650c81b3121924e62d185f50bf616942d485eb0c5a051c185862b83960cfc27240e98966167c2b5825101d2168c31584e5039624e45fd85f70b4e196c5fc846297f7168c2cf8195031a12a425181a909aa27fa49cc4b30b3e15ac13389388c5712cc2cf856b04ce24e4074833f0966167c2b483ef0ad609442d18bfb0b4e17dc3158bf903260c2c0d484d513fe06cc4804bff800e00540c24bf981d22fe25fec2b1055a070a5fdc65b08c62fe625489428bab06540e584e5067e1e32074cbf708da11dc23a84670966167c2b5826704a215a41f781430b46117422982b10556102c1e38bf917f62ff41d88be107120cfc31b863909ca16942d381e10bd618842ea814b028e0b2c10f822517c603a44b04be38b4616845f14bfd87de2fec12881430b460ac415589d114262ff427281e100aa2ffc60082cb07662e744b24c0185de2e6c4704bff8c4218942d285a90bea17b40c6814703522fb25fec5a30b3e0cfc18684d317ca286416484a30c4e06542fec5ab0bf92fee2d181cb09ca0cfc1ab8be113a207444944bf98966167c2b4840b13be00444824bf788ee276c00888fe97eb0c2c5d9819497e716ac2f74bf18bde0b345f7c5ab0c4d16e634985b897db05640ae813d134d2f7e1a38bde97d7168c2d08495092e0b8c0ac82c917d3051c31286470bd92f9e236849497cb0b9c4f340e9803a03a408780cc9013168c2d08487091220225f1c487091222825f0c3b1059a0e2431086930c6d2f7e250878c97bb19fc3154bdb872e2f425e6c5a30b3e2f325ecc3a907112f5e17f8bd5802e001a5e9c6470c79197632e846297a3118c1c3865d8cba2f3e335863a979b06f426a4bcb88c617ac3498658979305740a44bc786522eaa5e2c329177d2f0e32e846297831a442f24bbf89422eaa5c2cb850c552ef601b80a2977706a45dccb8903251f6e29187da911f14844474bb78b42167c10b85128f1b2e9c185478b8b46167c3c6878a976b0aec2354bb38bf62ec6323862c975f266c0ae89fc975b0c8c1844bab974e0c225d4c5f50b4a17ac0a34ba7971e18aa5d2c21f02952e8e1668ba1972a18a25cfc5a1078214ba3c6c5a30b3e131426387d68f171e34260878a973b00740034b9b802a001a5ccc463059a2e5e32c8b958d2618825c9c463170e06525c8c67f0bed2e0e5c18194971f169c5c6c65b08c52e2e0d983290f392e262318b878bee2e1633f865a9707052c2fa8b818d2617aa0ebc5a303ae13825bfc4d51375) (ReplayFast.packedGroup 6 0xa1c14688390fb201f407940f585660abc22e80db0056317c2d085a311720f5432585bd0b3e22ec21381250d5a1654022885f06da113421c8099088222c40358737187603d400340bb8b461ab40f681e903ca1df43db87d91356066463440b98b46184c2cf88bb04ee04942d088b90b2a02e405e80bb0e6e03bc11d828f054e168c13887e70b4222e422e82b3055e036c6428c870db600fc30d8c898936251a643c5a30d5a07b40f481e50efa1edc3ec89ab0332001a642c5a30082011436d81ed0ef9186e01f80410dcd09c62d085a31172167c45d8505041609c44a5447d8c36252a119c5a108fa08cc2984c2b8b4611dc6154c8388da2faa640c5a308be30842724c7f8b4616845f34c7d8b460ac4155814f03c231d625b84de984700042d185a108a60acc15882af0556009401080270242061439b847118ea12544528c2301562234037891298f700042d1845305660aac6118021111a231c090806f0e6d31e622f845d05620abc0c282ff006531de2d1845d08a60abc15583cf046e229405680ee98eb168c22f82b305620b5c00d82d5111a028c42f86db006201bc4634c738402144a638c2b3055e117406b46318c620412188c5a308be116415982b1055a0cd4188805500b20c3c45880a1021630ec44686db0e1e1cdc03780e1122931ae1d988a498c3034c34786530ba5041e13b81068fc31414630466d8fc219b44ed82ef13c12e1624a803d092d1b9e2d186e7090631aa373c5a3170a217a2e0c4850dcd16c62d885c0816b117422982b3055e0aac05a8c0d002a04822eec6a10bb919f6349867c98df05b409f47e18cda0bcc3f0484793e628241d88a188f4b168c2cf87a5108e22ea636c0a50db531ae244877c983b279c1918a02970b12143b2487b8b3e168445e85a31176117c22e830110ca120c01888da90ef16842cf88bd0a4222aa423c4c50f751fbe2d1859f05620ab43f784d88f4b168c3d247e185d227c2019c5a30b42126c45c86eb0efa217c244803311b51e9626084c70f6d1d9e2d185a108be117415882af03020bf423984948e070dbc27a41758b4616842398175092d083662a85a310ee167c43e82ad056208340e487a509862522373c02f11b51b4e5cb846284e316842cf8512841b04cc62a85a110f6167c43e85a310ee117c22e82b1055e0ab4106848109061214423876712161b4c5c281290e06071c09c87e104e21b9c17f818508fe075a373c23d0056011437383db01a6084460e85cc83af12dc0eb4c1b88be117415882af007a306a5ffc02703091c0e2d0887b0b4621dc1068483108e12143b3890b0da631542cf887d08b20acc1568702970b168443d85a310ee08342418847090a1d9c48586d318aa167c43e845905660ab428287e102721c0e3d286c70e05242e22f82b30562010c0524703821a1c0a408c5a30b422032106c9470b42168c22c82b3055a0434381820d101b11b424b420d841a1f844a38c550b3e21f42d1887708be0acc158813902fe1e9405286c70da51a1e2d185a108e605bc24b420d976e167c43e85a110f608f413885050416251c0998595041a18042d686870a820f64423813f0926168443d859f10fa141448589470b46125c0bf800911bd201e32b84628ff7118c5c283068fdf047c0e147dd8bb21a642e647918b6219c237bc50104391b9622f82b305620ab400386e50272012c0508053038d1b9615882ad03911b1e261805f12111a9e2d185a1092e011424a466d91aa234c17388da89ef0ac41578bfe81df117422c86c701de0e9a13ac5a30b4204e424d410982fe04f2077c5a3101a168440884f10fde120c1ec836b0b3e204c353859508ba116415982af055a14043ee879103d6130c13a84f70cda19bc2d685af0d2e1a242be8541084e108412086f7100e1b9408480db01ae03bc5ea47dd8ff616842cf85a309e2144c24d87dd05620ab46354c6998be001a3fdc5a3101a168440884f10fde1fce24189468d8f167c40987fb0b46203427887ef0fba117c22c86c7067a1fca363c4c1057a278a278cc690fe613c4015845f05660ac40528c6d0d8d1d4600689e289e3117c22e84f109020c042d1880d0b42204427884850ea2010c3638c690fe631b62d1880d0b3e204c26087dd1212018462e86f698d704e40e444f18b3e204c2d1880d09e213043f98c698fba17c622f8459067913c63ee85a11022168c406859f1026165446e8c6909e219bc2d7868918da17c43fd850307ae15022f8c5a110221f7446e8c6d0b46203463484f10cde16bc2f889e318d60f6c37280450ea2004c0b34c6d847e09043a880450dc931ae3ee88dd0b46203463484f10cde16bc34485a11022165422e84590a8214041d344f18b4620342ca84f098d307bc0f8875100861b1a633c45d05660abc06d4c6587fe27ea631c1f106de13da630c2710af9269634c86968fbb12ac3ee86a708d611b44a3461d8c8e18723eec5a30956167c4d284d50b4620342d08811090a1d4415782ad0fba04e410e47dd8b4220442cf88130fba14144a549a58b4620342d0881109061fbc2428751090212ac353859f08be117426a82fb0b42167c15882af08d6144c23f81390305186e4a68537128d139e231861b0d22195a0d6c9cd121206b44d244e589ce11942724c5f88ba0acc15780d7002e036a62ec45905660ab40864c5b84d2)) (q (ReplayFast.packedGroup 6 0x117c22e827501060bea13ac59f0b4222f401982718fe6219211ec23f04821e0c02286ec83db07b4409423b8b46168422f845306be11b41688494842306bc4d1403f8b46167c01f820c83db167c43b88ab015a259206fc0df0e161bf407286ee81bf037c39380e11065044e15b8c0a8107020c15b800681eb167c2b6408385620ab40418053006e03d2083c1cb09c9040e2da85e281eb020c02a84590b46167c22f80f5066a136207ac05508be116408140e392120c944f1408388b20ab415980830216117c15880a101c603d402d80a9061e0c4c05b40a98b46167c10684d90f4a02a207ac45f08b2017407a8103867208343d2894881eb168c2cf84b109a9038e07a81991855037e07180df0e6503d604185a30b3e0ac4156805d038e12bc269830f016d02e61298192816f168c23b84de8107117c22c82b305620ab405c805100ae02840868083041a315405440b5828a26e2054c2b1055a24240e380a90d6601a435f40a980c2018c3784083855a116402c805708be0ac42d1859f067212ac26a8037976e070a019c5a308b20acc1568033021a1c3a019c5a308be0acc1588037014a1b6c019820d00c223a201fc4d90f4a2422019c45f0066116419a40378b4600ac041889504221bac2cf88bb084e09dc01b85a111720f6c01f409593020ca44774037806600dc05385a308ba116422982b3055e0aac06e811d0e6e037c0708839116210642b380a8810700cc01b80a70b3e168c45d8277084e168445c859508b2114c15982ab0a060f5c04180dd023a1cdc07088b1083210542a583810af61a6c2d786430731020e2d085a31172167c45d8037014e09dc213845d05660abc08383d7007f049412080d30fba040a019c033007e168c04188b1081a016401b80a70b461ab422e845305660abc1558007002a006c09083c90e6e229405581068067168c15882ab055a0abc01b80a7182e1bac22f82b3014a1b6c01f80831162103402c86ad08ba114c0038033012a00bc3be8c1b1846124c1e480b5114a02ac39b40958b46117c15882b3014a1b6c01b80a708ba231463d806106f20832019c5a305620aac15682af014e305c375845f0566029436d845d08a6217c0198031184623641e48c6b11a9020e01f8059006e029c2d186ad08a60acc1558095087610fc44687370242020c0034095807e037404a40b588a6029c15582b30242168c2d0845d016a008400f86eb079214bc63b4095806e029c2d1845d05660abc06b809511d100fe01b80a70b46114c15982ab023a1cdc01f88b101c210fc4778211012b1bac2d085a3117209041ed859f117609dc21381250b2a117c15982b1020617642d685cd0c96034c226802b012a31b201fc92f0b460aac2298037014e0acc08e87370d5a0ab408980df107202dc0f6889501ea152c135805b007d084601b80a718e107b62d182ab08a600dc05382b3023a1cdc06f8839016e117415780a98152041e06b86ea807f00fc00340a98b460aac2298037014e0acc08e87370d5a117405580a9114a03bc1c583cb0a5a11aa07ac59f0b4622ec13b8427024a168445c859508be0acc158850307ae15ec34b869b0d3a16b42d785b30b9a192c32185db089a0e6c083832b041a0c34446836506c21b6c42f80a512160104015877d0dd608fc06940b7855a0aac25e84b904d500fe2d182ab08a600dc05382b3023a1cdc01b81111222029c2d186ad05620abc15682ab002a008400f8c170dd631e463b846f08d500de2cf85a3117609dc21385a11172165415782ad007e16b434b8037016e12fc3f0857d0dee1f9a05bc5f1006e168c15882ad041a02dc0e487b70f4a01a448440b7806e1fba027c01501e900de2d1859f1176168445c8277007e16b434b84270b2a00dc25f857d0a062254280845d08b20e9a01bc45f08b20cf402780b7041a00dc05b820d0b461ab415882af055a0aac4758c331212005c19187a51202071c0f4c05b000d00de2d186ad08be0acc15882ad00c201a436d87b7014200dc0e380f580a6001a079c3231865013e01f85ad0d2e19042cf85a3117609dc21385a11172165422f845910be0f6402788950a0615f425f833d041a0af41cd40b9897e117c22c82b1055a015c02c81c706721e94106404f816e168c2d088b9009e140405c817f0b42117422c892d074211f41e282350a6502e62d185a10dce3222027c0b708be0ac415985a30b3e22ec2138125007e16b42ec81070b4222e413b8601026602e43f3804f0db60284079827502721b9c4a340f38b3e168c45d8277007e16b434b84270b2a15f425f80b7002a1ab422f84590f4a083419c80bb80aa001a027c5a30122017c02787b68173141411e8210809f04e40258c5f009d02de2d1803f0b5a02e405b88948173168c22f82b10566029436d86970bb2167c45d8277084e04942d088b90b2a1164281857d097e041c030833d041902de22e8459176e0e9a01fc5a3024a168445c85cd007e1bac1ed8241019d00fe22e82b3055e035c2d085a31172117c15982b1016e1b6c052861b007e010464440b78b42168c45c80b9114a09c43f380bb016e08fc07a877c816f168c13887e70172229430981250b3e168c45d82770b2a02ec153864b0b461ab463485a10b4622e41ea859f1176109c0928595016e1cdc220844d06d20c4410640b78b46114c15980b701de) (ReplayFast.packedGroup 6 0xffc11e87a70e0a01a443340e193f2286c1a3832910ce1bfc070872a83f726344bf8987068e0ca410688670aba20720f6c05300ae016c2d1845f08a611dc1af84e5033211942cf84d502ce116419c819d08f211b420c82b318760ab4085813d03da07ec4c08a05136a27fc4cd80df175e06d439f85510e7907ee22c82ad0566042c0fd821c83db07b447f41fb8b46167c0fd83ff047a221c44487050d8e1e9a11ec34700de27cc194872c83f70ac415782ad055627e450d81fb13510876477897f130e25b40fdc347065206d43cd41ed921223bc480890f03930ffc5ef416788be116419c84530832168c2cf88e512422454495892507fe0ca40b341c387fe12945d5416790e221b4261879c81b7118c5cb82c881b3119422f8453019e034e23b835e81a311b44e184650b46167c22f845905620ab447c80d1138e0cd419284d3139a071c23b89cb1386168c2cf845f08ba271417d82e7108a1e64261884081a3119402a80cf055a016422f88f908da272c4e184650b46167c22e82ab061e0c542698569139a274c135832d06a6271417d82e7107e21142ab8814819f168c15882ab09ca137c23c81e0816f07ec05040978f7e1f6c3e6409186e230b2030c59d09e901061be80a0807f0ad410981c2807303340648017049a036a018c015013a05dc025402f805e00c400a803f00a6025a018c59f0b4222f4159845f0562029436e81290062029c63386ed04820f6c01c868b0b9e033a018c59f08be0ac415980a50dba04a42d088bd08ba0abc06c86ed04820f6c01c868b0b9e0104432803101a501062cf845f08ba0bf40178021007e014c04840398b3e117c15882b3014a1b7443d8481006604a4017806b0b2a16fc33780410072318a01fc45908be00fc19a802f00aa018400a80978b3e02463578006807f167c15882ad10fa31540e387bb007e01a462e871080c3167c159845f05620ab405286dd00c2025c04881c6812f167c43e87bb00c600fa048cc5500c3117c0178459066a0cf4257806106aa02da030c59f08be16842d1845d05fa21945f3866c808b117c22c82b1055a071c19c80a8806f2fbc0a44035800e005417f402f805e00dc01a894a8077249c4918537125100e62cf845f08b212fc62e833d0e22018443e402f8b3e0acc22f82b1012e00e401d802f05f20112017c59f007600cc048802f0b4222f4432804b090605fc4a340458b3e168445e803708ba11641d38045112d024e23d8b9e808b252c4a0847d072e11ec5cf89448073167c159845f056200e405186dd007723a44648093122100e62cf80330b4222f401c848310ca117c22e848105f500e62cf85a1117a00e411e80390076251c068859f039219c4339868d0b4222f42ca81670f0601140bf86ed07b600d42a041c98066165427a416782b22042068c59f00660acc22f82b106de025e05086dc807700cc2cf81ef03e21e0c02186dc807331fc4a34035806e167c2d088bd08ba116415782ad043a0e9c3f48507112d00be2cf85a1117a00cc2ca82b308ba114c155802f10ca0dac24183d9007600ac00d801702421ce404b89f112c2059c376803500721b743c181f1047e13d433886730d1a034429f41678246167c2d088bd07b200cc241859508ba114c12080ab11560f3c28d8c610a7d034628d83b7061900ee01d8097805e31fa01dc59f08be0ac415980a30dba00cc2d088bd005e2194241892311b6024c483402f8b46167c22f845d00be1b74017833f05a200ec17f846d012e308201dc02f05a200cc2cf805f0dba0dbc0f881290b4222f42ca82b308ba114c155802b002e00f401d81210f061bb439c8485047e0f6c27a86710ce61a342e8853f01a2146c18840978396168c2d0845f08ba0bfc24b814f012e026c5f588cf012623da04dc8d5012623fa04bc91f17d62462017c59f0b46117c22e8891012e00bc01282ff0136311c2368c748137168c272402f8b3e224404b805f0dba168c159845d08a60abc15580d902421bb439c806f118e00bc27287831836124c63e409780660d8c2cf805f0dba07c409485a1117a16541598453055600ac00b803d02421e0c39c848500de13d404c80838cea194c2e1405f8566117c1588bbc808307c41b78096806f00cc2cf803700821b740f885950b4222f42808c5f0dda0904138848107b61504344868b0cde1c0a020c2b308be0ac40528015014100de13884810a02167c2d088bd0b461654159845d08b2114c15782ad0556020c015817504ee0be40868711024a00dc376824107b61504344868f0d16194c2df866f0ba6034405380411216125c23783cf046e07b2020c12500561204019859f0b2a0ac415686dd008e07c41b78c6302fe09d404d40378b3e0ab422c82b3021a1c440928271010609dc01584810b4222f4357845f0562010402286dd0f06144411f800702ce017c03087bb10fa30c402d803682cf00cc1b781f10b2a117c22c82b1055a026c2e186530be619d40b38c63026612fc0e4833d007d0c46055830d879e22aa13bcc7f04e109d602f84bf03921eea041c08304ea117422f82fc84eb168415782710b460ac424d849508e62edc0c042718b3e168445e80330566117c158827518be1bb4138827710ca029460d86dd0b821e0a138c59f0b4222f413a8033003609c4143c45f08ba0bea13bc59f0b4222f43f9803284eb))) (q (q (ReplayFast.packedGroup 6 0x51c5f18851090a214a21fc96514160ecc2d58389028e18dc5f1869309fd034603b8467055e0aac06883d58b4616841ea88090fd612143f6443988ba114c1e38a1313e2281c1d885ab0296087c1128961084f007406640d388ce01dc23c8475055e0ab4155826b01a50f5e50a8985094e094c5c143798b56052a0b3c47908ea11b423282af055624ac4918919019e129c19f837908ee247c23a892908f2246423689230b42167c104825106fa0d4c1d083c905fe0f5428f877f0a9e059a1eac5a30b421d343a784830e8d0f2623b846d078b01dc233845f08ba2f5a1d0c47908da0e6603b846705620abc5ea818486fb247c49485a30b4211742298913079e08941db88010ffe1214241803686f3087c11b835306d32f2c0a4435380ee119c0af832b97aa231a03fc07f062b0c5448d4325803a09da18ac47908ee11d423689cb00ee119c27b8b9d138a274415882ab055e0ab44d685a30b4211742298955079e08dc11283b706271ffc188c74b090a2002187c5510a9e2fd2186c76b0eda120c3ad42ff8b421b9c3c0427780ee119c00340978b42025c13b851f0a3a1ef213bc5a1012e03bc29087ce84eb007408c808e843b0cfc18541c997e2052a03fc46d08f2036403f81cb039228144da84a7043909c62418770843b03a43aa41fb913a154444f41c981b201fc0e5847908ea12a40ce82511725067603b8467055e0aac06940e58cc2118a03fc47701b211d423c846d0b46139419f807f140a280c4f584a701ca2e640ccc46707520ec41c889fa81cb281450184a7136a0fbc07280e902cf118c32c865b0d2619fc31085eb0d2a0b340a485230ac503a64fe807708ce057c5cd88d681cb01dc23382af05560944069c20901a32e7411b407f8b46139419f847701b211e4236807708ce12a403f80d301a2039427b80e91886196432f865b0d26191c33f86210c5a17dc185830703260fe401a816713e628241c883a90599059e2d185a10b3e131c262810b916e1dec244885c806b01dc233845f08ba00d2074c0a91771039623285a30b3e134c26a831f03522eca068c4a901a2037e2ae8557005d034e25483ef01a3059c18540a98352283c0d7813d134501fe23285a30b3e2e9c183831f09a6072203bc07700d6034c06884650b46167c159845f08b20ac415682ab08f2036406784dd00b20c3c18a80a10216134c2b481c704d602a403f808103a2037c3e086f30f861b1c36040df80ee034c068847900d603642d1859f08ca033c18784d309ba016418a856905620ab40e382ab04d60acc22f80a108b2042c054807f0102074419f8209043e052c2f686470b7601cc03a80df01ca15744c640df8b46167c3e887d30d8e1bd2040c8f7036626ea03fc2b300d630ec03f81d10f0e1e2438e87850f1603944c3407f8b3e27040cc897080fb07445c3407781a6034423285a30b3e0acc22c8453055a0aac03b807d033a014402a807f021624044c08479136a02141358419140a03a406f825309aa27fc0d9808081d3067402a845901a60ab40d4805100ee01f44c080d108a60aac1358419140a03a40f6c2531771067603b807d01a6034423285a30b3e0acc22f845905620ab4155892100b20c3c18a80a111ca042c48a84d30ad2071c492892b04d602a40d9819984a602060f6854f0f2d01f619f80d306060364028807900fe020406980d1095211942d1859f08f201f426a819d010a15ac2b488f7137609441f78329036606620cec30308b20ab4159810b008a117c19c85a30b3e114c155826b083207ec0ce8271043a1b2437c881f0d8e208210ec303043a0ffc0e442718b46167c138419d83f6117c18184590672167c0c5819d0f92154413a41fb8606116422984190b3e07ec10e81c907fe07b20fdc30308b2114c20c845f067209dc13a419d8606087412981c880fb034c06884a908ca168c2cf82b1055a071c269831f0ff501de03b807d00aa01444c080d301a2168c22c8453055a0aac23c84e5136a072c042826b083228140748253032a17d4070c693041217ac5d2407d81a61194067407781c2067402884650b46167c26a80d301a212a423c84e5039601dc03e81fb010a15ac2b488f7137609441f78329107a06520fdc30308b20ab4159810b008a117c19c859f08a60aac135841903f609d413b82ff0a9e157441042ff8b46167c436870110e21b1c36842778f2615743ce427586061164229841908be0ce4487898d14362e2c0d9879301ca1c7a0fdc30308b2114c20c82ad0566042c2d1859f039207ec10e825307fe09c641786fb10621b1c365421d812a261a0fdc4a90b4d07b63ca85510f61072648783291435067618180d301b1066641e819282cf12a45d340e18352034c06884a90b4613940e585a681a7117c229805300b6034c07084650b3e15ac2d1819d09c90386159805300ae30ec158845f0142016c23285a30b3e1164229841908da11e423b835f09ca072c0cc819d09aa0ce40b381ed01c228144da89ff093e118c32c86930bd6051c0ac813d175d038622c82ad0566042c0e481fb01c20ffc35e86d100d21ac20f6c05300ae016c2d1845f08a611dc1af84e5033211942cf84d502ce116419c819d039611e420c82b3187607b40ac821d140a26d44ff823d893e1d5210ec459055a0acc085821d03932424477890f039223fa10ec1fb01c2) (ReplayFast.packedGroup 6 0x1e3c3ff88030ffa130c2d58a1a83df114c22c841708fa07bc2d5889e83f711b423280e900ee119c2d182b1055e0aac0d384e5067e07ec11b820117aa061409f41fb856600d4035807708ca069c1328c3b0562117c07480a117f62edc5e6845d08a60f1c04b8379056600d40358c3b08ba114c1e385a10b3e0d8c07781fb0a3a1364423880f13f215d44fa436388fa0c442ab822512ba18ac4a84311936608944ac41fb8d8601b439140e988ba114c1e3807708ca16842cf845905620abc1558427039611b426e818301d206941338265082e3014188821f046e08041e4851303f606644d989f113f226644fa85ab02ba14dc3bb41fb806a01fc13889f113720d8c4fe407f88a6116420b81fb00fe213a188c2b3006a01ac61d845305620abc236818308ba0f1c18883798192317c066431189fe00d418889b912c227f411289f106c70d1c0e443118b4203dc296831103df114c22c84170b4211f428f85ab113503a615882af006a01ac155842708da060c26e81cb08ba114c1e385a10b3e065c6298209043e08dc1e480e907de157c0f7836306f226cc4f889f913320c540ae851d0aa615762a8877e86f30ac415781830b420b141d88a0d140e26dc4ce844102ba120c3b6436385620abc0c1827113720de450341ef85620abc0c185a103de15741d889b313e20d8c4cc455d85620abc0c185a1140e26dc4ce8363862a05742ae41ef8b4616842cf884910ae214442a88530eba205c3668363090a08fc0f7828b04de04a430a40e980ee119c60280e9020202fc00340e985620abc0c185a10ac603a40cc89b313e227e44cc83150b56057428e877681d303a41388a148ac70ac41578183006a16cc0cc89b313e227e44cc85ab0ac506660cc83b1141916ce074884913f20d1c502447d938208944b3442780ee11940d382650b66080423682af055608dc159803500d630ec1e4847c84e316842138be304e111f601a806b00ee119c2af859f0b42144c5ea866d08fa16d639487c700da1b3a2d9c07717f611940d3826508da117422983c7012e168c272833f00ee119c14382b1055e060c00385ad07aa27c450a89850c56281a2d6c0b50cda005c2d685038b420c5428f85230a0502d62d085b3062a02d43b245b38a3e148c429403588f200d22d7c42710a612143ae403588ee00d22d6c9b9044a25822d5c5ab18ca260a2d5c3fd07f226022d3c5a30b3e00cc4578551105d01fe4c68a0d07f6281201ac07f006a15f6232859f04ce15aa17fc537100100d603f82ff08ea00d22b3c3ef0711124e19f8b9886af127c231432b8b4616842cf88af0aaa1f8c456850514210c962cf8883110a153c43f41fb8b3e215c427854f10a903a62cf81fb01be20b42a7882a806b076c195807708ca069c13285a308da139401a833f06ae03a44fc89ed12fe27ac1fe84a50f1903a62298459082e124c19280e88ac705743af41998b4206641d88a0713060c541ff851d0ab3155442d84870eed03a6233807709ee10fc07489bf0aaf26dc31589708927287c506898d140a0fec5f0432b88ce0cac1c8807708ca168c22c845303b613940d3835706fb099420c432b80ee119c22e8453173a0f3a074c2cd0c421a4c314865906560c54074855908c503a6195831508c6167c252854d01d21de21a9c4a508c50cae4c289fd094a0ffc18542ff88ea0bfa0fdc59f03f6209a17fc5571232247c03f85a10b3e0acc15782ab08da248c17f826518760df410f823704020d4c1958513029200ec2f7860f0cca12421bec2b308ba0df401c820485ff11b449189291232168415782ab0412124c11b83a107920d4c19582ff0abb14743b045579252247c48c845d08a60ea42ab83ce8ab72e3c34a45578b4211b41e4892306a60cac01b83a1062a147c3b0432b80ee119c177832a892701fc03b8465034e08240e5821f0926052a2aac5a30b42216445684890ee906762d185a103391506242881a89eb10fc27a89f6887f136421f453f83963132249c5ed0c8e189449182cb05ce247203fc07f092611e4232859f0ad60ac415582af055a26b41348084892711d423c84928a671fd428f88808a5b168c2d088a10a3e1ffa281cbe30ee113fe26c84f593da0ed44ac44d987620edc4ae44278b46109a24dc39f0a21124e03f849308ca167c2b483ef0ad609442d1847704d202144df89b30936102c1ab89b709ca0ec40e583890c7619ac2fc8195031a128c0d48b7e893711942cf856b04d202142b483ef04a226d425484630952168c32f865b0c8e19fc31685f706160654083c33f020d124e232859f00fe15a448c808508220362220c3150b46168408585510aa620d424488188217168c2d0859f021510fe50583b312c910e62d282cc884f1dbc5f18850862b168401986e705fe121c431418f890a121c3e340a988ca168c2cf89f1059a188434985f5031e06a426a80a8833b1f543a184890f89059e233840d072103de2d08033115212143b940d3843e082203fc07f062903462aa855b005d01fe23c847708ea11b403f807708ce11942d1816706ae139418e81cb07de034c206819d01ee03444e089bf136626dc25383b10cba0e22068c45d08a60f1c01a846700ee13dc232831d07de10e421f89f701a2087c112842712b110fe232846700ee0c741f780d1043e109c2d185a1087e08944ae83b10b56)) (q (ReplayFast.packedGroup 6 0xacc61d846d039601dc23385a30b42167c0cb84d5064a0c745ea838b0a220cac10f814b0bda17bc323860f0c4a1984342834b13ea0d5e29b852886970b2c17788dd06ae238a195c5a108be00d403582b30562028c18a847708da0f5428f866d050d0c9601c8465189600d4192821f029617bc307866106560d1c1a989f8865728141ab89fe864b00e4233845908ca312c2298419071e0e4c18a80350b4208141ea820b0a3e0c941a389f912fe0ffc2ac4325807211946258a0513fe127c23186590cae1a4c34885eb0cee051c2868baf06272edc500430d806a01ac02f84dd007211946258091062a063c221847508ee09c405382b318760e0423385a108b2114c0cc83910a3a1064181855f050e0b141b083d306960ee431a86730c890a1e394806f0d9d063e2d1818f050e1224242884a850f168c2d0888b090e2132138c31508ba114c15782ab079e08dc0a2c2710331024623b846d050d017e23b805f0626051402f85a308ba114c236847509ca284c1868090828b017c0a2831388ea26fa0a2c46d028a017c03b84670b460abc155847509ca284c11b80c50121051602f8039040a082c2328c4b00ee068c0d485a308ba114c23a84e5142627dc50f833f01220ea41e782cd078a187c31083d50d221a4c0a285e50cb2047e232813708c6269c24f8bcd143102464fb833f007211946258a1f006a01ac23384530722024408f8be514320b2424f86d280bf11dc02f4097881a0c7202fc46d00be146c15782ab012e08dc1e480b5128d025e28d845d08a6025c4a3830d879e0f2405a405f88da017a17fcbd50145017e23b805e819b00e4232859f081615a202fc5a30a36139419f807708ca069c01c803500d6119c2d0859f0566114c15782ab0afa099461d805f136626e44e080cd043e08dc10083c90a2626f429b82ff07520e44048811f137626c42ba82e710c10bfe16685290c4609de3358680819b26e44d9833f04ee0ea41db8953079203342d683d484ef15f44e089b3059a1884349865904ee0d5c4dd427788ca2f3407bc98f002626c202fc947056600d4035807708ca069c1328c3b0072119c2d0859f08ba116407b83a9071a017c1008513074d017e02f831504e3148c1ea405f88ce00d403580770b42001c02f82710a3a1484278427183f60514392806d0d8907ee38d806d0d7103de229851b00ee119c22e80f7079e0f240fd80c5818a001a0fdc315006a01ac2d082b308be0ac41ea81450a3e1c6c03686b90146005c13b40f78a36168415782ab033203dc1e48237031a051428f8770807311dc23c8038833b14cc44240b58b4202d20c7c5a30b420c320c6c5a30b420c4a068c5a10a82154a067c1590ea9026e4f88a130762281a01cc475007101fe15682ab010a09aa01cc45d08a60f1c03f89f7007200d44df89d103a20ac4155806b03c211942d0846d019e284c19f809b087e0f241cc80b5833a063c3a284830e81026e2d185a10f961f34166848517d100e603f857d143e26fc4fb845d08a60f1c2d0859f08da284c04d843f07920e6418a818d039600e410f814b0bde183c33080b50882118c068854d0aa6121441d40b5942615f450f8a0b0b42167c22c845304ca065c100841713162fb428983fd016a0caa0c6c46d142615f450f8a0b006a01ac03b84650b420acc22c8453034e099420b8c3b13160ff42af8555016a121424385b4816b1ddc241875e813701fc2368a1313ee117422983c7013602d41e48399033102d62be8a1f006a01dc233846508b2114c15782ab046e02d426e818d068e280c18e841703df0994104418d8b3e1164229888511060c942a8841704ca208a05ac965006a01ac22982b30556048403b8465034e1c8413281111315026e2be8a1f1416117422983c7006a01ac03b8465056611640e581a704ca105c61d898b07fa157c397806d0da901fe03f82b1055600d403581e108ba114c1e384650b3e11b4067833f01360f2405a821f073207bc0fd827103a2052c2f586930bea0bfc0c6856b027a00d40e8807708ce06a40c88bd5094e238c3368a1502be1d020c6c251040206340d4813a85ff07ec23285a30b3e2ff426a8847094606440d7899d07622662138c9b3076226da0fdc9c9076227120f7c199039300d44f889b9017e07220ccc5a104e216ba05ac3c908da0ac4155803500d6078404b83a1017e0f5428180b4817f272c0e889b8813700d4035807f08ca033c19f845d08a60f1c2cf82af055608dc04d856918b60fbc04289b317c226da04dc20905620aac01a806b03c2025c27f846d0b42094405f8bb701d2074404d89cb05fe273a074c2b1055e0ab41558934817f0ac4155803500d6078404b8465019e0cfc23685a30b42167c157818317fa135405f878f0ffe200c400874b0986121450740bf806a0c4405f82cd172a17d205fc47d013626bc4c789bb094e06bc0c9409b83a208944aa407f8afa03a45db8465179a117422983c7006a01ac03b84670b3e0acc22f845905620ab423681fb09ba07bc1e4803906c60694103813901422f54003810d017e03e420b866d180a01fc0cc884713f227d404d85ab0aea1b5a1b1c1970402050201cc03500d60acc22e82050412099461d803883df07ec26e857d01d2117422983c7055e0aac11b84ff08ca2f3403b82090b46167c22c845304ca065c20b8c0503de) (ReplayFast.packedGroup 6 0x161411c8b268b0b316c138821f042e2d3c17fc5370ea619f4294411382260bfc2c2458784f6071a2c2c46317a6158c55e42ff88c62ec41d882d916460fec17f457d8b6e1a92089c1130af712cc2318bd3041d149e10f8c5a869715cc27584c882270ec4259811315ad0cae0d98329099d0bfe184832316910b662598112851b0cfc183427184d2081a11cc65d0ac5089e1a382cb17420c1a0b1c1630966118c5e981e30ac62c9c107c2690ab1078e25983b102262d320b1c54b035e078c10f875308c62e344038b9509e22ec45e98b9109fe2f040c8819312ee072c14681630ac6089c16c82ff02c204dc1c4820f18b62c8a107c2cd05960c1424384cc82c30a3411c826d041e095429b860704e205840f3848c85ff09440e582a485b3316c4b7420f84da09543058603041d089e62d8b2482c70ec41d583b5075e148456d8ad707520d2c19f857b06160c1c09b83f10642058c49985b70c0a089a0f1c1af08c62e345e98b910326094456d81e305650a96259847703b613a410ec3ef0439078e1d88ad709660ebc1d583a9035e2e345c8819103260a240e584ff12ee201c5e0846317621d4c33e84f10a9615ec09b81e302c60bfc16c852706560cfc152827506150bfe17f848504de132a2bdc2510416081a2b1c3fb071115761a382cc8ab30e2429cc3ef0ae10bfe4bb84850a720bfc266432b87520d2c19f832a807f09fc01f409780b2025a296c52d0065155e01a8c7c820b049408245558b2e164229ec59b0a79154e2cc857a89e71674279454d8ca617822a4c60f0b95151e32385d68a8b191c2e445438ce618d22a0c68b0c8514ce34c86088a0719ac33c44ff8cfe19a2278c6930cc51376348867688c7197c231444d8caa113226cc64f089911f6326844c88cf192c22644418c921132153c617054d10fe2d1803509bd04560918114822f048c08b40998252026205bc131016d01060988040884f00d43534417806a32021ebc24b1881029609880a4814704c405140a18262028218cc2b9063104860958120823b04ac08e438d85760e321e9c4a906110b7e15b82de85b70adc16d42dd856e0b721c7c2bb071d0e4615d8390863b0ae418e40d7825e035a18bc2b9062d0c6e15c831a8793167c2c543c78b4215221e2c5a10a8d0ee62d08544874316842a1439b8b3e16221ccc59f0b0d0de62cf858486c730ac03b435380ee27120ebc47903ad0d2e25982d886570bfc18342d988ee0adc27182d909d60b8c24543258ae615ba17fc32705fd0c36275833f09c50bfe190893305c30a9c22686510c310ace1c483ef03b509d61f783f50ae21644128869f03261a840d882718c220a9a11ec47706ba07ee0108c3e83b712cc2b8416783b60adc23b816683b72c4458f81c98232315a0cec0fb163d059e1ae82e0828b0d7407d411f86120e241c3832706460eac1cd410d894a129c24f8b5681f7014413a40d986462efa068c687006a168c2d0849702ea1d9a066c3b31731017e02f85a1033903165d0830a8183233c00488f6817f235400488fe816b0edc16640a9857200d42354091828a0c5203bc0350b4612dc26f84e103b6114c22f835f057211aa01cc72300de1b0a01ac039006a119c22e845908a60ac4157846d08f211d423b839903060f3c5db83a70719017e2d0805f111e03ba02fc51d0a461fe201ac47908ee00e403b805f05620aac01a806b03c2168c23684e501b226e44e580bf067e033450a84a70122059c1d481c90152087c31e4091939601fc06983d680ef11dc048807709020ac4155805f006a01ac0f0803908ba114c23a80d913a226fc0b381d1079e0f1405a409180be00d4035847501b20334048407780be00d403580d908ee033428d80910072114c28d845d02ce0f3c03b8467007210340b382b308b20ab400380c1021a03ea048c48105620aac02f803500d6078403b84670566117c15782ad187609ac1048237078a02d406282ff012103164e981d11381024605a85a108820244241848703f5024622083150b42167c06885b480bf11e401a806b00be11b406289b908ea26fc23b89b309ba00e403b846708ca16842cf82b30afa02444e0831504e2063c1a389b5012e30ec08f83d5047a11042af8325090e120c186432588820c542d0859f064908f62be89c1012211b44dc8475137e11dc4d9807708ce11942d185a10b3e065c10084d50a2626ec5ea89bd0aea233c29b82ef10c1047e159803500d6119423380770072017c26e80c508ee26cc23689b90122063c1a389b5012e30ec23a89bf04e2087c5ea832a818b00e42328c4b006a01ac02f8475018a287c23b89f708da284c26e81cb00ee119c2d0859f0566024418a818f068e280c04b8c3b047a06a40cb855f0412081c220821f0416052c2f785eb0c1e1a4c33085e7023e0c9614380d181a212142a88762823f121c08f423d807211946258a1f0b46167c26a8bed047a2862186c55d0ead0b16392806f0d890316236894700720aac02f847708ea11b426e81cb00ee119c23282af061a099404b8209043e08dc0a583c50bde063c3078661058a03140cc42c5862a00e42328c4b006a147416289f906a627aa162c5a10b3e0d1c1628a0510361544430430d88ee11d403b8467012209c41868325018a0822192c30d075200d4035805f09ba00e42328c4b0122063c23a847704e2)))) (q (q (q (ReplayFast.packedGroup 6 0xb601683b508c62e345e98b9105660944609402d805a2e1c0a2c46d03960ec4039c4b3054a1d4a016c26d08da12cc0168b87039607440398b4116222aa4191825b0b3a0cfc0ce407383a2072c2598463171a2ec45e98b9109fe158c1868323161e2a9c0a28b1c805b11b41d483ab075e059c16f8c51069a0be419f81d104b6064451d85f50b722e04039802d028d059e5c68b9102cd0d36628833f06ba096c55342a5972a0a3e27782cc80eb1d4c23185b917022ec403a814b06160a3c11283f504aa04542a6860c82cf118c5c68bb109fe059a148c22304420b820b3c995132e064c0c8830d04a20744193832115521104319834d06160fbc1fd816684db06bc2318b8d17622f4c5c884ff0326094413682b2843b2ca45558b150392087407d426d896611b40d7830d06420c9c0c881d1032609444bb83a907620eac1da83af00260a3413682de851b2aac4ea8b15088218cc1a6830b07de0fec0e48b2884db0ea462882f906ba002c5144227869a150c26c421b82c2086c113826d16762ce43a98463172a2f4c1c282bf059509d636982ca84db11b425981af0ea6118c5c68b9517a62e4427f826d04b60b345a4426d867e138c1828388844f05842368229044e0b7419f8b3904b70c8c3fd422785f2089a114c01315a9086e0b083b115ae0ea423682df05f2086c113ca39001a2ce210dc013001628fa0b0c4bf0226152c259821b0ea6118c5c68807172a2e042788bb117a62e4427f8bc102d604dc113856305b2083c0b0812d1639089e1d882d914f9080e2448148826f05740d78bc9026e064c10f820b04a2080a0b0cb1f12fa25e40ae81af179204dc0c881610325086e10d801315a5086e2c58b4482d706cc19480f307de0c22096c2e7059503d629485250b2e0a442be855481e7064c26782510649032e0ac813c818f032c5c68b9108c62f4c5d887530cfa13c45ca8023096605a40638563091e072c0ee81df032206540d98251054a096c29b812d01e62cdc1148aa505ce0c8c11340f3835205ac0a0821b01e60c241f780f511da0ad2096c4b304b614dc24781df03ba05a4096822906462c041318a9684b711e4294828d043e05640aa422996c21574558412d835212cc23c846b000a05ac0a0821b01e60c241f780f501fe04b410c413b856e2fda063c4b308f2201c26e8b8d09fe2e442318bb10c3a0ec41da82d9018e08a412d8309060e0fec1c1833f166e2ca416184e30a6e0bcc0d4850d027628da12dc32315e108a60b4847902d608a4191830907f60e0c4bd897f0586096c1798a3684532c5410b82310409031e23c816905b20ebc1da83ab07620ea4259880709ba2e3427f8b9108c62f4c5d8861d018e08a4184830707060cfc27181a904ea14dc136850c84eb2d8416182f3027a05b452342298646276c4eb8228823f14dc28640c782d212cc0b5811f06120c1c1f7833f087e0864097812b018e255a10cc21903b5047e0b5850102d20c9c191832113b6275c4ec89d5043211f40ed854107de047a131c34717460c1a12dcc6f02da086c0a98155053a0ad2065c023096605a4152825b01961d4c2318b9517a6123c2b181df0b762cd2065c3810a360ec404d89ef0195096e01184b3171a2e4424781cb032206a409e814d18b508ae12c82068433096c131416b843205ac09f41e3867e1fea065c479075216cc2da823103c60774065820504b21612114cc5b04e208a41158c2684c7098c15a426d8416050211cc251032505a623c81d502d2054a09dc16d041604ea0b1c3470169008e0b1875308c62e545e9826d0472007c01380230b5e158c2e1827502a2316a13ac5c1035609b42d78b8d1722118c5e984b308f2149c29c82750329149e3a98b950b5e118c5e985630a4e170a13acb8d1722118c5d887530cfa2e54259854b0a5614a42cb82930a7613a419f82cd0616265413a45c184da2e345c8819304a217022e1ca9d0aba2c7a2e0c5af08c62f4c15945bf85d20b2a2deca33001a2c3a2d7c3b1076a2c4211cc163171a2e442318bd3096608e424781cb0a720652146c48d09d6131414684de8a7309442ac448f88f2054c27484e106ea123a277c33f09d113b619185390611123e0fe8c2e847309b45c68b9107620ed41528b110472072c0ca825103c508e613683b1054a0ed4588847904710a962598479056e11aa136c26d051306bc2de426d900e2f040d7800b171a2e440c981910512072c27f897708c62ec43a984f107520ec41d583b5075e0a9413685bf08f2055c0098231162909b623c802705be31440a982e3067e0564248848f06160c1c09b853b09de13b41fd83f1064609b44ba82e0854b0ed41d8800b08f20a942d785bf8046006451a42a588f2009c2d74163854a118c5d88bd302c62c841fd856306160ea41d8833f168e009c62845bd88c62e345e98b91032609441594163854a12cc2318bd302c609a41da8558854b11e40d78463171a2ec45e98b910326064412881cb054a16d415945bb859a0d1c55145b58b66008c11c45b387620ed458d45af82a6056409b820b04e116b62b1830b07520cfc61f459d87f6158c2ccc63907a516460ef8152861b064418384cd03960c322c5c01315ed162619f82dc89c7064426681cb09d6138a2c2c24d056908e6118815683c708c41044163962608c462d411382c62b6c0898b3f03c6) (ReplayFast.packedGroup 6 0x5b416c822304b60034522823f068e077c113422388c608a42d28b5f047e08e41a381df155904ae058812a81c315c42b5842d01c1087648289030569031e06380b1171a118c5c88bd3032a09441d882b2841f0e5c28741138a6e142a067c0cf0225031e06380b1019e04ae00b8113853604f2063c017097e06240638113025605bc0b3c13f027a09fc61a412b82ce2b5a089c46d002e051409d8ad68193085411540c7897e031c08940b185b2083c05881cb043a088c23684b3002e2e34231875317222f7427f85a517020a3c23683a9076e09540ac817d02f2052410f8c5b010a08241308259056a04bc09580c912b509560b584b3027a06a41868323150d088e00b8145171a2e445ee84ff02d62a0a101c00d148107560bf813e828b11cc101411b842e0752058c20f028a0b641078b8d17222f7427f816b08c62f4c0e5825504c602c408d8a7507f6158c18483ab075e088a08dc25b06160fec59440b188c6151400b846d04062a54028811b067e03ec047810f01622ada08dcb8d17ba2a5402880170a360c2c1f7827104d2316c08082130392046c11b4263802e11b41018ad684ab005c0e5846d0406074456b420f85b2083c5c68b9117ba13fc0b58a60847f12fc247423984b6290c17782c884532db40068a48844f2ab40068a2a843b2e345c88bdd09fe05ac546420f897e031c08981d103962e342318b9117ba13fc2d28bd302d6083c10e82270ac629d41658a7705ce29ca113cb8d17ba0ec41d583af14ea0fec184830b04470c9c191832113aa2764113421d971a2e445ee84ff02d615ec06e8b8d17ba0ec41da822304d20872111c25b067e03ec536420f88c62f4c2d28b8d17ba12fc063811303a2083c11183b10596158c55182e7153d088e5508aab07f62eb2107c46317a612fc06381130966083c0e883b1152902c61da80b084330dd416e420382de054a0eac141040e06a411c41cf849606120d8c217040906ae1fd8b8d08c62f745e985ac833b05fc17c8498805b00b4317414b8b120c2a09bc433079103ce0e5819481a728b40068acc802f005c15d8c0f01a5038614183c8802f005c070801715a10386009813681a70674111825b01a60d040ea8b8d17ba0c8c18483ef08760cfc3a9867d1702118c30e85a509fe2e4407084b302d603cc0d581b10452052c0a48219039e11b42a5839104060ea44cf89a10a5614a42aa823f183d08a610f822918b623c44798a6f07e60a42101c391071e0ea41c9852904060b0a10cc753170212cc10c422985ca0eb4165422381c22e345c88bdd09fe05ac53d40d3971a2e445ee84ff02d6034c0708a7c80e70744039893883ab2e3427f8bdd1722038400b8a7f02d712cc0b5419d81c212cc5c68b9117ba13fc0b58a7882e70ea416540d381c206740b987531702075401080250036003451380d3146507565c684ff09662f745c8832308ee0c340d9825b06120fbc231861d067e005c16e82e305860e4c1c78a7e82e703840b981d48433052c0e584e883ab005c5a1419d81c2005c59e8173896611dc5da40e1802603820b8c3ef07520e42070c01701c204dc0b0c46d00e104de0078a8681c303845c68b91100e2f043a98b8109fe2f74259816b026e2a220a3c40308121182070cb8d172213fc5ee84b302d62a02038c4b31769008e3338806802f03840ea819d002e008c00f8027003205c40388263001a289a038c00d1479008e0b881d5033a16740708017097e152c011848108e6096c5c6846302c22f7427f8bd303560c241fa83f1070a0e541cb814712d225ac259846b056e2c7c1a0846709b226943c8806100e1051e0ce8171171a2f7418483ef002e12fc01181d504b60cfc0708223159e098c259843f028e11cc4988a910432077c0b98152844711cc09d42218b320e220b8c0e1033a05c453d421b868e10e20eac3b101c22b3c00b84bf004611cc0ce83a9004e078c61f419d81c20c8c1948a7a82e306cc0b0c463171a2ec45c884ff0612064c26783ef04a215cc2b640e1802e12fc01180e10511051e23981d502e2054a070c3a90762004c578800f08e6009c16f82f900162892058c225016501c626684c90362154a016c5fd0321005e2a5816108da00b4070819d0ea6118c0a38b81035606c410d8017044a052c0e881cf0161005e3a98b9500e2088400b8b1115322c3c165801505d228ca00bc01d002e2aa455385bf144d08860108025153101c65c68b9103a201c449c421b97620ec41d583b5075e086c2d78b41132e265400e832304b62aa4184834303a20fc4148814a8437009400d85bc828f12cc0a3419d896606bc0a3c463171a2ec45e98b9109fe064c0c88977061a09440e8832706460c8415983b107560ed41d7828d0042009454d40e184522b2a069c1d100eb08940a5402d82c200b410d407384a201ca038c46317a6158c3a9867d170216e403a814b0692088c11082550c1a14cc2a686a3022a155403885250252166c614402d805a2e345c8819504a203843a9407381a6052a016c02d036206cc0d5826d03a2073c0a38073044a02c63a984630b8a19f45e980b1016614ac2948563024e090422281170b2e1534153407388da09b401681b3028e072c039826d005a06cc0a381d10396118c5e9856302ce2d045888aa9163e096c19f80fa82cf11b409d414783a20ea41d8834d14f9)) (q (ReplayFast.packedGroup 6 0x254019823913b902560798481004600ec01980690b1a30742ba85a10b3e117422c832304522804049849a80d303cc01d8095017a0f641b385770b2a119c0348989014d02f645f83231181029e2a582e3004603cc019803b0a9e15dc2bc80a70aea120401a85a10b3e02f417983230452280446b851100360a9416f40bd806600d42d185a10b3e27744f283290a220414152852f0e0e147460e40a78b461c24082832d06522772034c0f3007615dc1ec859506ce11042ee85b70aea008c019854f0a96168c22e845908a601a405e84130b4e03ac60e87310b1e147408a8899014e0f2a05ec03b01e6008c019854f0b46117422982af05560aec05e80ed01d603c43988295022a029c60e851f0a3a201444c8237182a0f3a05ec0f3007615d401180330a9e15442a585a30b42167c2d38c1d0a3a20a41528511104a0af44f240698d1e1a94019851b0a7a0a8c2c9403b81e6127c01180330a96168c2d0859f0b2a116422988b707b200ec20988af01be10f42d58807106e037433384c909960d9c20f80bd0a3601a438680eb02061cd2034c12504e601a431841038b2a048c14a832e817b168c2cf84590a96114c20988af083e16ac06e8033087a168445b859508ba30742c7851f0a3a202c45183cb014e02f406186e90e6a049c08a8103089900ee2cf85a300461aac01a803b08d5018e500832313c900ee25b859f0b46008c355803508d6120407982e30216052c2a580a908be116415882ad0556062c41b826b007619b40e383390f6a018c43a403b8b3e16842d188b705c600d422982b1055e0aac08b8185030e009c5db82df05ba0f0c1ae84db0242157c01d81eb0fad045e06e85a30b3e00cc171803508a60aac015801b05be0b741e1835d09b604842af87d70e6a1b64149844506da01b40f281168317167c2d180230d5600d4235854b090203cc171810b0b4222dc0a5849f08b2114c15580df100e22bc33384190992132c18f81a903ae062c00d82df05ba0a941e1835d09b61444090855f0c7e00ec0f5c73500da1b620c5c1a9063e0b8c240803505620abc0c2802705ba0b2426d818b0c7d075e171810b090219b4031c063029b00540b340638b3e16842d188b70066117c15882ab082e02840f086d9029a018c405851f1219059620b835f0aad052e24f8093100e199c264822906520592079c0230152168c2cf89ff01e6075c45783f901be282441b81eb029628620f5c59f0b42168c45b8033015214dc28f8a1718e6202a0ebc59f0b42168c01180f3116e00cc2a580a903ae286429b851d142e228c152851083af116422984130152052e049834913e503ce05489ff094a008c01985510a9e03cc4e6814b0912075a0a5c54b0b46168422c8453115a0df441a40f38aa212942d1823901ca0cfc2fe80f280470b94171848700460c340548335139a230c252836b006a16542318bb10686109414481eb09e619d41a589f313c60bcc17888dd0b6e006c1fb814a869702a41a4c2e713c50d0e252834188c62ec407285fd06250cd624184c30aea130419a80a90b42117c22c82b1055a2edc0e283330f410cd614489ce861b0c3426084a5064f12dc0f1843e861b12940ebc0a906c6075c0e587551375008e1728483015216842cf845f08b2008c1868321898a0ccc43c4313894a168c18383d3067e037c079c0f309c90c3624182e5015216842cf830c804716842cf80a900460c3618680e310f10c36054845f08b20ce2011c4a5061a008c267430d86460ca447e4289894a03945c685fd17ba0a24083c5a30322041c18542ef89ba201a174c13903890b9624182e3090202a401a85a10b3e117c22c89ff093e08a44ee8333056e0bcc46b801b05be0b9443c82bd1786140c00985090626266a172c0a913fe152c2d0859f098615d426087a1140208342a78c59054a1b9428c40a9895602a208bc117013216c42ef42c993860bcc46842b391b6002448342a781a2276c64189b0854b1164229838b08250a6e27382c2805b12a401642278ad615a41348414805b00b418340a98152168c2cf845f044d0a46255846a813700d42d083a90a5e026a054c4af01510a3e0108166851b0fe41c4428981be064a136c9930016234a131c265034d034e00980d284ab009c0c042498ea613c4248423f87de09442b6415382da054a11cc54f0f1908a64fe89eb05ce2772113c459066a134a111c9f913d20b9c50a416585620abc15682ab120e23fc1738c3282a700640a9415d803e13da0adc15b11b60574467415b82b605944dc420384920f120b7c429083105ae207838e826f07dc05240cf92c2257c15a40b183a2033a00bc0b1057612cc00b80cb88da11aa00bc0cb0162005c5c68b91032a033c1288b8d17ba2e4427f816b096601c423c84ed1501046e2078390819702c41018b8d17ba13fc0e5816f171a2f745c884ff02d61d4c27884b3002e12fc064811b151614dc09b83ef08060c2c1e4833f0ad6139412884eb032612340d480ca826f15a409b838e8407072c5c68b9117ba13fc0b58a8902df0c8c12d8309067e0fbc25984e5069615a20b3c2bb1889023e08e808e828b09fc0f982b4825705b409e40c788ee0b72058c017018e02c406740c7818e02c400b84bf031204ac101816f02ce0512101cb4b171a2e440c881a9027a05fc101412b8966031c00b812b15b2) (ReplayFast.packedGroup 6 0x284c02f822501de00e428e82c48007050c0228c4f05ae0ac40108003006a168c155846b09ca12dc0f0404585620abc0a1801b030a117c01080a3004a00a40018943006a0aac11b804505ae01b401180f1062a0f542358081096e2742040c453055604842d082250a3e0a1c489406d81520ac415782ad0556272c50780cf142612841128116808b0ac41578143003606140108453055600940908943015200d45dd833f008a283c250825b13c1011615782ab028608dc011819901220f544b288e1015e057c38b403d937202444df402983120ac415680a9038e0114014802700da00f409e406d8052009c019804500da00d42d185a1017a01ee24b803d829e105a014c04500da062401a85a30b420ac415782ab03c200a41d48081007a125c05e8033004a313c11b807b01220b44272407b8152025201ec0350b46168415882af030200f40c140298102011403680350b461684014803300f62e1405e403d807a1252014c18905620aac0f085a3004a006c06d807b09ca0b5c01481988103062402282b1055607842d182af027a04940c4804505620aac0f08416808b01b44a184a90006000401a85a30b421174229801f0042007400a803300f604f40ac815d008a12541718081079e14c410f80be8103313c4a68275055e0aac62782370a5a02a42cf89f30622130c401407b806a168c2d082b1055e02f40c08496808b030401085a3003a007c1d48c4f09ea01b44a184a9031202a422c82ad09ca0cfc03d839107de0c2c61c80810c5201145c081230a460522091c0a917f1030600e801f0752313c15782ab046e01b44a184a90152072c040820904a22ea40ca406d8006000401a85a30b42117c22e806d027a048c010801502ba0bf424a40bf818200dc05f412380da04f40c485a305620abc09180271892049600d818504761392036c189006a168c2d0806d024a048c48b80271892006c06d898f119a125c0e889a302be1cea092c0350b46168415882af003e008400a80330302125c4d1406d806a168c2d082b1055e01b400f8021002a00cc0c08497128d01b60c480350b46168422f845305620aac0918027004a312400d80db0242028c24b815b0e261ad439d806d0016231a091c9430952062401a85a30b420ac415782ad055600cc20b81cb03c2053c62381510322125c06785310bea248c4f88a13172a058a08bc0350b4612dc29f84e0822b15d42ad85608217015c080410787860e42071c2b1055e0ab415580e3065230cc19180e38152038a082c30f1435037e1fd838681b70ac4157801b04a902f60548211141d025650c81af134d01c602d81a480d3016c0d34063868e036a019c033020e025401184810152168422f845d08b20ccc17d80bd0752018c4f28323041a210c28e8c4f1439018e22f845901520ccc22e848105f601dc0388323020a270c250859f171a01a45c883ef0326094406f856d00c502f6011810708be1164054833308ba120417d8095006601dc08580710646276c4e180bd020b168c2cf8104817b12843a98069172a0c1416340718152168c2d0859f05620ab44208845108602f428284850f3201c43ef410b88ba117c24082fb00ee02a415882ad13ca0c8c05e81c70f31041e0548948812b02a44a4803300ee008c24080a90b4616842cf845f08ba116415882ad012a041c19989c305f60c8c42088430f3212140e287590272144a083c48108be117417d8095006601dc01180a908be116419989c3064602f204ac023090202a42d1859f08be117422c809506660bec05e8105898a131c42e40bd8b46167c42084c3108902562cf80330942168c5c6828917222f740c88193020e072c12883ef09ca15b419f80630ff501c617487588067008c03b89c7015227fc2518071067e025450185a10b3e0ac41568753178613c4281843f096628140198a010aea14dc28584910416056409f81c5133606bc3dc4033804627ac04a8a03015227fc03b89c709461d4c5ca84f100e20cfc2d184e5006610fc2598a0508c618745c68b910b42167c2888393017a00bc26082c313b902f60e58a0313d602f403b89c7015227fc25185a10b3e117c22c81950322154419040338066122c05ec51d059502564f58023012a00d42d081730a5d025603b89c7015227fc25186d280e3008c03b89c7015227fc25180db13d5008e011803500e2008c259859f08b2114c1134023817a0b8c01180f3020a02a450d8a05094203ac0f180350b460252082c0a900c6286a081c0350b4214c2079c035027503c6240803b031d03b6254859f01ca118c2fe8bb1032a08fc18540eb856e00d460440dd835a03744c881b311e903760d781b511f1029e00c80a6817b12040118222814f05b4026409585ba3124272403b806a0ac4157803a80d3039423185fd1762041a031ca05064627a201dc2dd00362ffa011c5a10b3e152c011803301e6127c01d854f0aea018c03480951756144450040958b46117c22c80a9066621b401980350b420a9429788690a3a2eac50140698152168c2d0845f08b20ce4439406381e600ec2ba8023006615442d185a1098e01a441a87b30b42168c35480a9006a0ac4156846b033607145db806280d300ec07984c7004600cc2a7854b0b46116422982ad055601a406e84190b4e1ebc135819706c501a6011803b01e6127c01980690886))) (q (q (ReplayFast.packedGroup 6 0x102c1c84063848a0112030c29f0186112c090405f897a01c2022c1f904f6007201fc2cf06bd00f6098812f003205b4023403b89aa135c1418437073100e61ee80378892008a01ac40b063500ce25980ca805f0234044844b01860a7c028811c805b10ac218838e8007000c0a2402b8006051a014c003007d008e0018460803b0ad4001c003057200d4600400b86aa0c72001c00b0006253a00bc4a1002d002e079800a800716842d180350006125400582f9003a09b4001801d0b42168c01a849500160be4069401d803a002c00185a3006a168424a82f90d0e2edc0118029005615d400688de8057117c22c80a90016000c19989430646083428d85a3006a168424a82e305f212942cf82af055621e428f851d08c61fc4435861d046e003416183c311be0e5c46c40298b42168c01a8003092e056424a800b128612942cf89e5136215d401787530eaa2e040e5814909ca148c28f802880472edc0018687003a117c22c80a900160ccc2d180350b42125417c84970a96250c2cf845d08a6008c4f389e5012615d4209839d13be0fe443888af1166224c26285070f620f5c3f24023928600745db8323001a117c22c80a90016000c19985a3006a168424a82f90a96250c2cf845311c2237c0498575082623641fc8870803b000c00580a90b4600d42d0849505f21d4446e400380160adc0548035003a000c60489cc8007000c00e89470046250c25285a10b3e00ac4e7851113860e4c191829a8007007400580030126251c0118943094a15d401589d10a6e1d4c5e184f10a0612440898159041604fc05485a10b3e0ac415681c5132204d43dc402b81d6002a014c2cf114d000e4a184a50052000c25280a905620abc15682ab14122f1c10e4029815200744a184a505620abc15682ab07f22724504821d06520c9a00ec943094a038c1a040039286002c0018035171a118c5ee8bd306160cfc5ec8c3e801700cc005894300ee272c2548b890066002c4a18077139612a45d38943006601dc00589cb005a285400e83128017002c014802a8017002c0a180770b46117c22982b105560d7c0f084e4805701dc15682b10152071400581430066250c01a85a30b42117c22c82af00d600dc01c8497007a0604015833301c603743c386bb0f3e079c1b780610106026201cc0770066272c05e8033005a285403b89cb0512250a01bc02d001600cc03b8943039600dc01c8c831332004c1534037801601dc00180350b460cfc26f8469006e00ec622807e806f01dc0168033128600e4016800b00ee000c22c845302ce01fc20c8036807700b40198077128611642298413006e00e64e580bd0512285201bc077055a0ac405481c50016050c4a180350b4616842cf859508be11641578497007a0604213833301c6037435d86e30f3a08343c987a10f461e7c094836503e20f6c120843b08420a2c13782e0805b002c0198943006a168c01d8037007212cc27081cb067e02a40228c8313e60d4c4cc81af13b60c8c016404580ee03b44e5403d806a168c2d082b1055e125c24a8043030100ee22f845306be00e201bc03300ee00a44e5800b010a00a402880330006250c2cf801d000e059c2348a07013615a41f78220805300d42d185a108be117424b80290929002e00580d10b4600d42d0800b092a125c22f845d01ee00a60bf82fc8017002c01989b90066117c229835f000600d40ef8157128601dc4e584a913e20cfc15882af055a0aac00e83070c522e541198231142602d4067401d8152283c4a18329120d002e019800b137200740148036807312cc21f4037815200cc50780771286117c22c82b1055a0ccc4f08323038e1e6a014c03313e2250c2d1834709ca077c491401d806606a403b89cb017a04ac159400b81d2168c01a85a1092a0b8c03b894302ea1a1c272843f0966072c0ef849d00160d4c031891a801701dc05480dd00ee0ab415880a9038a250c00e800b118e0d1c46a401d8152168c2cf802d0f521eb43d584c10209002e4a1800b13320d1c48b4003806a168c2d082b1055e0ab415580290006007403b8033135a272c00f807a803b000c01482b1055e0ab41558027135a007462782d70089007600180270042246422f82b10036028c22982ab004a048401a85a30b420abc11b89bf003a0b5c16a8495007626e401180f1062a0f5428f8286803b000c01382af0556009411b8029055a0ac44d680350b46168400e8497007a0b44022401d804e0abc010801b0b460ac40c2823b006d000e01a85a30b42000c24b8495003a008416880378aae139200ec5a3006a1684001849505c6125c0ac802900ee0d4c01c801d12aa017c4e88c4f02060ea410f803680bf0edc1128036807316842d180350006125c22f845302c9000e014800300ee00cc4e54003828600a44a1845f08ba114c15882af0556009400d8021181a0484051818500060b8c16882d5189e08dc01c805f1226231c494815f044a1c543a580ab0dc1017e15782ab0286313c11b805f031a01b40af88e1044a232a036c7190ed201bc35b405f855e0aac0a1823708ba3034054805f00da258c46589650942057c290824880db089405780ad11c2057c36f405f8b46168402f87f70e9212143fc405f81de1684162851d13a2011625b843e80730abc1558143189e08dc22981210b420ac41568923019e) (ReplayFast.packedGroup 6 0x14dc07a40a782e21572050c4a906d10266010809905bd012e0bf80a701de012c03c80a0810b085c0d8820702620a5c04285650b0603b41354099825e0b72012c3c3004a02640834129825205ba0bac3c3047904de1d882fe818f2e445f980728047006c01181af05ea031a024c3e907ca0122080c0a9020104be1dd8174824b0bd4011409381260d5402a838b062d02961f283df0719024e0498465025d023e0fc8586810f021c05281370552023a06bc1250342035a0d9cbf30365083625a82b9181505a62038168840729840088af483d707ac00e41d181ba074410981ff84ba00720e0c225076e0704096400d801a288a0fec05b006d069e0d38283045503fe1c78207050203fa0f0ca7100a229320d2c4a709522daa0b4c401004504c6289851707ce080a068c4fd101900fe224803e808b081c02282048103129406840198262006201ec0810079021613e8084823b006c0b440038532000a073c05704ca03c40f081a4811302e412980e6810f021c08e808883f72aec55c8397156907de14f801c810b1594042403580aa00d208fc2ef023d04ae252812a835f0d640d741f3894a0d1c09541f186ae02cc2a4868481b30ffc06c41eb82f204f20f3c1e703d300440068a2083cf28bc0048a5a8017015400540c1872202661c68c3f0182111c2148099004507961f583b8808b0a5c0a0813f048a01120eec47503b9017e103805f0411078e29b824880bf090c034805f0106000a01bc391006e0e3a0f0c207016a000a0efc2450039077625984e083af09842b8419b83fe066a0b6c46d02d906be1a7802281cf17ec2a380e682a72be409c8b0880970be400d804a82570fe43c6410d825604340a984a116b1018e0d78062805f06bc0174037835e00da0d6c1af035905d60d78174806b06bc01a4095835e0252040c1af010101160d78044800706bc001402b835e00aa014c1af0051008e0d78022803b06bc00e41d384d215c20e8c235041107260df81fd0279062e0d7847b08520e7c1e080c1031630fa0e3c4a9061507160008048835f06bc008893c835f06bc47d41c18c4609dc1ab41b588ee13a20d9c5fd00e5061e15b818681770ae405d41af8022239a0c2c1f9030902ee00a80ba833b067406b41ad827e01140a041a786f20f242018433071d068e219856883430934102419d87c60fa41c6419b83ee1392050c37f014106660dc819782ee04f20cac57f095a15aa017c1d9005d046608c819507f60ff45b5419596e20ffc5b1411996662cb41fc8b2a817f0e4405f838e806f046401b419380b612f40d1418f837630620c6c26500ae067a050c1ff0141018e10b820500c6081a01bc3dd006d062e2238022806b12e401a40b9894e02e2095c4a3025505a623d816883030ae401080ba807b0ae40f44027804e11fc01e402f83a6007200fc02708fe060400f802f03fa0242097c35503f501062d28bd3025e0afc020418987f62f441608baa824708bc45a402f86ba08f40ef802f05ba0f7c0918300830f11dc148416d89f212620aac2f705b5054e095810d16b904ae25384a916f901de25283f917b500f601e807681d70ffc184408d8a2a03ac289407780ee054c0b6812b02aa04fc0f9829d011a00720c1c01114ad06061ae81df09c905ee1e0823c82eb0d6c1a8802282e70a142b5407b894205ca021c011149500be11e835d03be01ec00f802f00860b720b9c4a315c905a61de82f705bd059e1fd84a1175903161a380c50ab905961cb80de82c70044529415f8022297a0aec01114c1056e0d98c10801f003c52d415182a229ea0abc4a3028d05460078acc829f0044570414b94a2004455a414794ca004457c414594d6004457f4115893e045209dc01114a904e61cb8b0c826b072c03a413182da007a06ac0d5008d0476150811c825f0ecc16540d581aa035c1f6804a817f0f741d34037863a02fc01b4129889e11441d3412788ae116c1d34125848e035a090c38d02420e42091c34f09f61392090c429074d046621484310635045e166810b867e159c18e403984ce081a01ac40b006a00e418e4105874a11541d14103895202c200cc03d003103e6250832a81d311b407440a3848a028a07bc4b312e5036e25880da810306f40404035897200d2079c265021503c602b826281df11c40ce40978576025a053c471014d01a625e806881db06f40a040eb850a10cc1cd40e989f2125a071c41d089e106a06ec2350409036e0de81a081a70f041c840d187f22eaa067c4b30add030e12b820681830b7c1b98c3e816f02dc1bb837f09c902fe18d8371063902f610b8516816b081c1218208810312c40404063852e0504031813e80730dc4016839100720e3a057c261045e0822056c217027d0236125824302a9022e0458001011902ae0288119039202a607c842f1871029e17c801b05b9028e121813e81370f4422883cc81330f941ee82de812b07040df801c812701541aa831881230dec10c8c2e803f007c23c859080830ecc1c2401988f200640b6812b02a605a409f81dd00060064020824d027d01060238041014d0216216839a810712f414e829700d1020600081a5034604f40a0808104f20a640fa801c81030504125813c80ff05ec09f407782da01da03dc01f08f2077c0ab4077827a09fc09f40718676115c19b406f8a6214d41f083c680db)) (q (ReplayFast.packedGroup 6 0x2bca01cc19900ae063c01c403d831e064c03481b903fd00e613281ef016a07da01ac22d041100b604581e7005a02ec0a284a70162010a018c45507ce0e6c05e402d8116018c016815f15e600b60118031005a008c57f8a5b09522f0c0408bcf00ce0a3403e83a9047a2a4a016c023005a057c0118af3005b00b4018c0310022299a018c077002229aa016caf114b62bfc2548b8d08c607cc040812b17222f4c549833f07f212a40328067051a02240c883b31582072c07d8ab4804b084c03f4023800e080a00fc21302fa04fa004c009146100360a0808f027d001e0068017003e001c03c826500ae07bc24e80b5184a087c00e81b90a7e063200fc26902d6103c08d80ff186e008a003c01f000e0242011c05100c1007e01a800d0a02007c0458087001a079c0a680a6803f00942068059093a0e4405f83a9005a007a00bc215018500360038091001a005c06482670072085c0114017802e003415d81e7009e018c0b18b33153e2cc40188ac300be03ac01e825107de04545974017800e024400b803580c6024a00bc00d0a02005c06482670072008e109804b005e036a00bc00d0046005c02f80eb007a09441f7801114d604545324017801a079c01182bb009e005c0af4023801a079c15d804f15fe2a4c0188af300be03ac01e825107de045457c40178a020c0c09483a9028a0124021400d811600340b18ac0801b001c04880630126079c00680a4802b007404a8196801b011c0b08063001a12a404f815e801b0044531801502be00d403680430752003200ac01114c60b9c0118043002a03dc53481c103c6005c0a58159028e027409e813f037e00a2023c063008e12a404f8af2808f011c0548af2808f058449f893b15ee152c07b8afd08c61d4c40385a5176219f426e80450416047c089839308460e3c1c683ef0752071c1658361068a011a054c035014f031c02140a583ce018c0a284a7014a00440728463018e17f42d28043017202ec0d4812902120ea40968a62814b051412984a700c604cc0528af7171a118c0638b9317222f7433d85a50086073405c80bb02520ea416582eb014e019c0e18af2814f2a141ff80e7036e1582052c4a7021206a40f6409f881604bc05f409d845a09841044099896a032a04bcaaf1562044c559409394ce004457d409194ba0044578408b829e2962004c00914c1021e25384a9160d01d60bf8074806f03cc01b8b6a810b06e409e81f5033d01ee00a801680eb05b40f280e880df11d40374073896603840a8814080d703942fe815b04a212cc5c684ff06522eac07c83ef0649017604a81ea809712ec025403f95d600fa029c38d08290136134813080572f4c015404b84ce04c2018c4a50061008e25483470045012625283ff0189011e17680ef0bfd002e0058b5509462dda009c01315cd00c61a380f502e21e32015c3b10ab1009e1d98bc3019a2f3c08540238366041c31380a68043044408e400d801a04b200fc493062d00362d28072801712a42508b5a800f008c0ba802302f6001c57e801114d1001e029800703d200c2003c00d028600c4011800f000e00ac14780630302002c1d48021003e0044528401f844a007a010c1870219007e0088a6305fe299a006c031001e011c0108031003e004400640218062008c010800f004e00ac2ea818102be008c15b806b009211dc14880d8809300440f04031801e00c400381e68017008c1c8838d02521004049812700160cf2018c1e7006201ec0a18023056e003c027802b051e018c0c08b5100922da458b8b6500ea0ea40d1404987220214094403183ce01ec0a18023056e003c027802b156a03c402e402b804600842ea806300960114109819d00560e3409080a5009100ae022821308ca032401180210baa0eec1698031038a007404f802b03ad012e0118021056e032403180c1009a24dc1dd8403034e035c067826100960814109801d02ee027203dc1e7001e009c56a40538046008402985d48017002c0114075841a0692005c055095e008c0108355012e002a02ec225047a0ea423b835d004201745e180e50956171c5f980b300ea043c0e5808b09ca066c048405d81ca2fcc09a81b480170c640058331080e05a404383bb02a9013601180210099007e00f8022809b03041df83bb0046049404c4023841a008a023c00703d100fe03d8b04806f127c5b34025881a016401b4023801e11dc01281e701a6006c01385d501820eec1df80d7004602a402e8405071e10d4030825f04ae012c1028213003a05dc023804d007e066a030c20900c203f20d1c22505fd036656f80d915b904a61c881290719010e0218a92830b04fc0c2814081e712842528b7281e312a42528b5281530adc23b8c0880af099402b80f3031e02a2025c0a3046d001e15b801b0096001a075c4bd03f900fe1b9803e81cf1294075407983de039c14e80f08093012403c82da831713f40ee417387620ecc58c409d813a011a0a8c4b302e6068207bc2bb01ed04761db822503e1034e00d80d3078204740c5838c820f041c0a841a1896605be0ed856b085a0f220a8c4a900e504c60708206801f003c098413b882212e40e941318276054208bcbd30b4a0ec408b40c7971a031c07240738bda17ec039401389462c22007c013001d04be205838f0972068a083cbb1038d03d610d846281df) (q (ReplayFast.packedGroup 5 0x87c14e858100a6111c27284d1027a05641018005029217b40488041029500160a485ed012200ac57e40018036000c0f38009002609a42568025002e005462d856b0ae60274138820b053a087c0a1800d000a00040088159029217a426e801d041e024a00ec09702062bca009c1e70006006c0038025002e005404e8143001209a42568c5b0ad615cc138820b053a087c0068005000200440ac81490bd213740508b7b16f2044c5ba4011827a02dc06a400b80160324057805c801b09a406480ab00a20012005c21301460812004c025019202bc00a40038036000c004826700b6063c042800b116a02b404181de8013002410b802c8013022c0ab80090036000c10684b901620ae40218055173a009a004c0030036002425c80e100590026003801b04a2098412c800d042600745738009032e06a40098bb88007006c00182670022085c10340118036000c005c4bb04ce063c0b740058192316c13882690202084c14f82368007018c005801b0006007c064800500220072002c46d02f2034427e81e50931000e005801b000a0754084802500e60984001818b00510016005801b08de00cc2598005008a038400f80c904c2080400e8c030a6205e427e83e1093230f426f400b80c6002a016c141027e023c103400b80160112008c2610341002e0058213042a006c16c8031002200b4572803f006e2afa016c01100360854109803105b2002c62d821f15de00fc5768ae9026e2b8a008c01b042a084c01882d9001600b401a8a5f00222bca01ac4a908c62ec45e98039006a037c0b38138807312a4562806b14a500de0c480348017079c1098215003600c4003800b15ce006c00380b116162c0c01b806b161100de547807b149d00d62318bd30ac62bc41d88afc80630684100806e805b006c259804c8037006c016821703aa079a016c01b005a00d410b80ed033200940a081bb011a0074018825d02460f1201ac01b042e00b40768143028204fc0c2824f0119006e016801b006a06f40128141042a005412e81d901b500d600d802d096206f40a180ed027a00ec0e484f9039d006e0168037004a00d401680370072006c003803d028a12940af403d82ba00f42318bd3012605940af403d95862b2403b8ac6806f07a400d40278296009c048401b83ce00b4012801b006b00f40c7802e8037079c012802d0332001c01c80e3006e046402381d5042a007412e80350035011e01c8007009201c401281990036011c1d08bd102a6024c57b8afd0a6e2bcc52d832910dd01265438b63178a2dba023c0dd042a074200dc46317a6080c5e88389158207ec1d983b501222bf400d847b0356) (ReplayFast.packedGroup 3 0xf000200640f34001801e00040c18ad50003006c00180050002099c0c781bd01b6082409e8245005d001610b857f0a260654130813f049e06b2000c1e70002006c0018025095a008c064801504c2075c103856b07de082c2b98093072e16a2000c1e7000208340038003180e006c00282b9013204ec2568af50122024c0a58af715fa05cc11283570d062b0408b802100aa2a4a000c00101150016012809d01920052000c00303ce009400d8001001601d2000c1e70002000c00d8187001200940038105095a032400a8261013a075c104809b0ad6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19834 : (runProg 6 (evenMask 217) (s19834,get4 s19834 0) p19834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s19834 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5695,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u89 Z1281 89),Z6620,(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2326,Z3564⟩,⟨⟨Z342,Z5825,Z342,Z342⟩,⟨(R u96 Z1557 96),(R (R Z6961 u70 70) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2628,Z3855⟩,⟨⟨(R Z670 u73 73),(R Z6072 u70 70),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1870 u98 98),(R (R Z7262 u10 10) u74 74),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2946,Z5160⟩,⟨⟨Z1036,Z6320,Z1036,Z1036⟩,Z2083,Z3192,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5723,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R (R Z6714 u10 10) u70 70) u74 74),Z1369,Z1369⟩,(R u48 Z2351 48),Z3644⟩,⟨⟨(R Z403 u70 70),Z5857,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1606 96),Z7073,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u49 Z2687 49),Z3881⟩,⟨⟨Z775,Z6140,Z775,Z775⟩,⟨Z1927,Z7405,Z1927,Z1927⟩,Z3009,Z5229⟩,⟨⟨(R Z1090 u81 81),Z6379,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R Z2185 u74 74),(R u112 (R u96 Z3309 96) 112),Z5478⟩⟩,⟨⟨⟨Z185,Z5757,Z185,Z185⟩,⟨(R u32 Z1432 32),Z6811,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2408 48),Z3708⟩,⟨⟨Z556,Z5922,Z556,Z556⟩,⟨(R u2 Z1730 2),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u2 Z1730 2),(R u2 Z1730 2)⟩,Z2748,Z4815⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z6196 u10 10) u74 74) u98 98),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1978,(R Z7522 u98 98),Z1978,Z1978⟩,Z3078,Z5330⟩,⟨⟨Z1139,Z6448,Z1139,Z1139⟩,Z2229,Z3395,Z5538⟩⟩,⟨⟨⟨Z262,Z5786,Z262,Z262⟩,⟨(R u89 Z1505 89),(R (R (R Z6910 u10 10) u70 70) u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2487 112),Z3774⟩,⟨⟨Z622,Z6024,Z622,Z622⟩,⟨Z1817,(R (R (R Z7228 u10 10) u74 74) u98 98),Z1817,Z1817⟩,(R (R u119 Z2835 119) u127 127),Z4940⟩,⟨⟨Z1002,Z6272,Z1002,Z1002⟩,⟨(R u48 Z2035 48),(R Z7738 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3130 u57 57),Z5379⟩,⟨⟨Z1195,(R Z6548 u98 98),Z1195,Z1195⟩,(R u112 Z2274 112),Z3465,(R Z5624 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5702,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6636,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2333,Z3591⟩,⟨⟨Z349,Z5830,Z349,Z349⟩,⟨(R u32 Z1574 32),(R (R Z6995 u70 70) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2648,Z3860⟩,⟨⟨(R Z720 u74 74),(R Z6084 u70 70),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7273 u10 10) u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R (R Z2967 u50 50) u57 57),Z5183⟩,⟨⟨Z1042,Z6340,Z1042,Z1042⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3208,Z5426⟩⟩,⟨⟨⟨Z139,Z5739,Z139,Z139⟩,⟨(R u89 Z1388 89),(R Z6738 u98 98),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2375 112),Z3663⟩,⟨⟨Z518,(R Z5861 u127 127),Z518,Z518⟩,⟨(R u96 Z1645 96),Z7086,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2700 49),Z4712⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1934,(R Z7444 u98 98),Z1934,Z1934⟩,(R (R Z3023 u51 51) u57 57),Z5274⟩,⟨⟨Z1095,Z6398,Z1095,Z1095⟩,Z2189,Z3326,Z5484⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5762,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1446 96),Z6863,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2432 112),Z3758⟩,⟨⟨(R Z561 u73 73),(R (R Z5964 u10 10) u74 74),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7201 u10 10) u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2755 u50 50),Z4850⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6216 u10 10) u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1992,(R Z7588 u98 98),Z1992,Z1992⟩,Z3104,Z5355⟩,⟨⟨(R Z1147 u70 70),Z6468,(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2237,Z3428,Z5557⟩⟩,⟨⟨⟨Z267,Z5803,Z267,Z267⟩,⟨(R u89 Z1511 89),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u113 Z2516 113),Z3813⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R (R Z6036 u10 10) u70 70) u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1822,(R (R Z7232 u10 10) u74 74),Z1822,Z1822⟩,(R (R u119 Z2839 119) u127 127),Z5052⟩,⟨⟨Z1016,Z6293,Z1016,Z1016⟩,⟨(R u48 Z2045 48),(R Z7745 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3152 u121 121) u127 127),Z5391⟩,⟨⟨(R u32 Z1215 32),(R Z6568 u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2281 112),Z3498,(R Z5652 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z5706 u127 127),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1333 u10 10),Z6664,(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2341,Z3614⟩,⟨⟨Z353,(R Z5837 u127 127),Z353,Z353⟩,⟨(R u32 Z1579 32),(R (R Z7039 u10 10) u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2652 u50 50) u51 51),Z3866⟩,⟨⟨Z735,(R (R Z6104 u10 10) u74 74),Z735,Z735⟩,⟨Z1906,Z7311,Z1906,Z1906⟩,(R (R Z2993 u114 114) u121 121),(R Z5192 u127 127)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6356,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R (R Z2135 u73 73) u121 121),(R Z3235 u55 55),(R Z5453 u127 127)⟩⟩,⟨⟨⟨Z159,Z5745,Z159,Z159⟩,⟨(R u89 Z1400 89),(R (R Z6757 u10 10) u74 74),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2385 112),Z3677⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5865 u127 127),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1656 96),(R Z7134 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2714 113),Z4763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6178 u10 10) u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1953,(R Z7450 u98 98),Z1953,Z1953⟩,(R (R Z3047 u121 121) u127 127),Z5303⟩,⟨⟨Z1104,(R Z6412 u98 98),Z1104,Z1104⟩,Z2203,Z3335,Z5501⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5775,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1466,(R (R (R Z6901 u10 10) u70 70) u74 74),Z1466,Z1466⟩,(R u112 Z2473 112),Z3762⟩,⟨⟨Z590,Z5984,Z590,Z590⟩,⟨Z1798,(R (R Z7208 u10 10) u74 74),Z1798,Z1798⟩,Z2775,Z4871⟩,⟨⟨Z979,Z6236,Z979,Z979⟩,⟨Z2010,(R Z7644 u98 98),Z2010,Z2010⟩,Z3109,(R Z5362 u127 127)⟩,⟨⟨Z1160,Z6488,Z1160,Z1160⟩,Z2241,Z3436,Z5577⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5809,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),(R Z6933 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2604 113),Z3829⟩,⟨⟨Z654,(R Z6045 u70 70),Z654,Z654⟩,⟨Z1832,(R (R (R Z7248 u10 10) u74 74) u98 98),Z1832,Z1832⟩,(R Z2862 u55 55),(R Z5101 u127 127)⟩,⟨⟨Z1022,Z6300,Z1022,Z1022⟩,⟨(R u112 Z2058 112),(R Z7753 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3157 u121 121) u127 127),Z5405⟩,⟨⟨(R u32 Z1221 32),Z6580,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2300,Z3510,Z5678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5713,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,Z6684,Z1348,Z1348⟩,Z2345,Z3619⟩,⟨⟨Z378,Z5853,Z378,Z378⟩,⟨(R u96 Z1600 96),Z7054,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2677 u114 114),Z3875⟩,⟨⟨Z761,Z6120,Z761,Z761⟩,⟨Z1920,(R Z7360 u98 98),Z1920,Z1920⟩,(R Z2998 u114 114),Z5202⟩,⟨⟨Z1071,Z6368,Z1071,Z1071⟩,(R Z2159 u10 10),(R u48 (R u32 Z3280 32) 48),Z5464⟩⟩,⟨⟨⟨Z175,(R Z5749 u127 127),Z175,Z175⟩,⟨(R u32 Z1414 32),Z6793,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2402 48),Z3701⟩,⟨⟨Z545,(R Z5870 u127 127),Z545,Z545⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7181 u10 10) u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2724 113),Z4796⟩,⟨⟨Z920,(R (R Z6188 u10 10) u74 74),Z920,Z920⟩,⟨(R Z1974 u70 70),(R Z7491 u98 98),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3060,(R Z5312 u127 127)⟩,⟨⟨Z1122,Z6428,Z1122,Z1122⟩,Z2211,Z3384,Z5506⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5779,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1499 89),(R (R (R Z6905 u10 10) u70 70) u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2479 112),Z3767⟩,⟨⟨Z616,Z6004,Z616,Z616⟩,⟨Z1812,(R (R Z7220 u10 10) u74 74),Z1812,Z1812⟩,(R Z2786 u114 114),Z4899⟩,⟨⟨Z989,Z6260,Z989,Z989⟩,⟨(R u119 Z2020 119),Z7666,(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3119,Z5373⟩,⟨⟨(R u119 Z1189 119),(R Z6535 u98 98),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u48 Z2259 48),Z3452,(R Z5583 u127 127)⟩⟩,⟨⟨⟨Z330,Z5814,Z330,Z330⟩,⟨(R u96 Z1546 96),(R Z6946 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u119 (R u113 Z2614 113) 119),Z3847⟩,⟨⟨(R Z665 u73 73),(R Z6056 u70 70),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1854,(R (R (R Z7252 u10 10) u74 74) u98 98),Z1854,Z1854⟩,(R u119 Z2867 119),Z5139⟩,⟨⟨Z1028,Z6313,Z1028,Z1028⟩,⟨(R u112 Z2067 112),Z7800,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3167,Z5410⟩,⟨⟨(R u96 Z1238 96),Z6600,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2312,Z3522,Z5684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6624,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,Z2327,Z3566⟩,⟨⟨Z344,Z5826,Z344,Z344⟩,⟨(R u96 Z1558 96),(R Z6964 u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2645,Z3856⟩,⟨⟨(R Z694 u10 10),(R Z6074 u70 70),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1871,(R (R Z7265 u10 10) u74 74),Z1871,Z1871⟩,Z2958,(R Z5164 u127 127)⟩,⟨⟨Z1037,Z6324,Z1037,Z1037⟩,Z2084,Z3202,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5726,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1378,(R Z6718 u70 70),Z1378,Z1378⟩,(R u48 Z2360 48),Z3647⟩,⟨⟨Z404,Z5858,Z404,Z404⟩,⟨(R u32 Z1628 32),Z7076,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u49 Z2688 49),Z3882⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6148,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1930,Z7414,Z1930,Z1930⟩,Z3018,Z5252⟩,⟨⟨(R Z1091 u81 81),Z6380,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R (R Z2186 u74 74) u98 98),(R u112 (R u96 Z3310 96) 112),Z5479⟩⟩,⟨⟨⟨Z186,Z5758,Z186,Z186⟩,⟨(R u96 Z1440 96),(R Z6841 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2409 48),Z3710⟩,⟨⟨Z557,Z5934,Z557,Z557⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7194 u10 10) u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2749,Z4843⟩,⟨⟨Z936,(R (R Z6204 u10 10) u74 74),Z936,Z936⟩,⟨Z1981,(R Z7524 u98 98),Z1981,Z1981⟩,Z3100,Z5336⟩,⟨⟨(R Z1142 u70 70),(R Z6456 u98 98),(R Z1142 u70 70),(R Z1142 u70 70)⟩,Z2230,Z3397,Z5540⟩⟩,⟨⟨⟨Z263,(R Z5787 u127 127),Z263,Z263⟩,⟨Z1508,(R (R (R Z6911 u10 10) u70 70) u74 74),Z1508,Z1508⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3794⟩,⟨⟨Z628,Z6028,Z628,Z628⟩,⟨Z1818,(R (R Z7229 u10 10) u74 74),Z1818,Z1818⟩,(R u119 Z2836 119),Z4957⟩,⟨⟨Z1004,Z6276,Z1004,Z1004⟩,⟨(R u48 Z2038 48),(R Z7741 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3131 u57 57),Z5380⟩,⟨⟨(R u32 Z1206 32),(R Z6552 u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2275 112),Z3467,Z5643⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5703,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1307,Z6648,Z1307,Z1307⟩,Z2338,Z3593⟩,⟨⟨Z350,Z5832,Z350,Z350⟩,⟨(R u32 Z1576 32),(R (R Z6998 u70 70) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2649 u50 50) u51 51),Z3861⟩,⟨⟨(R Z721 u70 70),(R Z6092 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7276 u10 10) u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R (R Z2968 u50 50) u57 57),(R Z5186 u127 127)⟩,⟨⟨Z1044,Z6344,Z1044,Z1044⟩,Z2110,Z3210,Z5427⟩⟩,⟨⟨⟨Z141,Z5741,Z141,Z141⟩,⟨(R u89 Z1397 89),Z6741,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2376 112),Z3665⟩,⟨⟨Z519,(R Z5862 u127 127),Z519,Z519⟩,⟨(R u96 Z1647 96),(R Z7128 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 (R u113 Z2708 113) 119),Z4716⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6168,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1937,(R Z7445 u98 98),Z1937,Z1937⟩,(R (R Z3025 u51 51) u57 57),Z5277⟩,⟨⟨Z1099,Z6400,Z1099,Z1099⟩,Z2192,Z3328,Z5486⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5764,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1450 96),(R (R (R Z6884 u10 10) u70 70) u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2434 112),Z3759⟩,⟨⟨(R Z562 u73 73),Z5968,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7202 u10 10) u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2756 u50 50),Z4854⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6224 u10 10) u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1998 u55 55),(R Z7590 u98 98),(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z3105,Z5357⟩,⟨⟨Z1148,Z6472,Z1148,Z1148⟩,Z2238,Z3430,Z5573⟩⟩,⟨⟨⟨Z300,Z5805,Z300,Z300⟩,⟨Z1516,(R (R (R Z6916 u10 10) u70 70) u74 74),Z1516,Z1516⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z3823⟩,⟨⟨Z647,(R Z6040 u70 70),Z647,Z647⟩,⟨Z1824,(R (R Z7233 u10 10) u74 74),Z1824,Z1824⟩,Z2840,(R Z5053 u127 127)⟩,⟨⟨Z1017,Z6295,Z1017,Z1017⟩,⟨(R u48 Z2047 48),(R Z7747 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3153 u121 121) u127 127),Z5393⟩,⟨⟨(R u32 Z1216 32),Z6572,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2285 112),Z3500,Z5668⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z5707 u127 127),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u89 Z1335 89),Z6668,(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2342,Z3615⟩,⟨⟨Z354,Z5845,Z354,Z354⟩,⟨(R u32 Z1581 32),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2664,Z3868⟩,⟨⟨Z737,Z6108,Z737,Z737⟩,⟨Z1907,Z7314,Z1907,Z1907⟩,(R (R Z2994 u114 114) u121 121),Z5193⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6364 u98 98),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2136,(R Z3236 u55 55),Z5455⟩⟩,⟨⟨⟨Z161,(R Z5746 u127 127),Z161,Z161⟩,⟨(R u89 Z1401 89),Z6765,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2386 112),Z3680⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5866,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1657 96),(R Z7135 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 (R u113 Z2718 113) 119),(R Z4767 u127 127)⟩,⟨⟨Z883,(R (R Z6181 u10 10) u74 74),Z883,Z883⟩,⟨(R Z1971 u98 98),(R Z7452 u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z3048 u121 121) u127 127),(R Z5306 u127 127)⟩,⟨⟨Z1105,Z6416,Z1105,Z1105⟩,Z2204,Z3337,Z5503⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5776,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1486,(R (R (R Z6902 u10 10) u70 70) u74 74),Z1486,Z1486⟩,(R u112 Z2475 112),Z3763⟩,⟨⟨(R Z591 u10 10),(R Z5992 u98 98),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1799,(R (R Z7209 u10 10) u74 74),Z1799,Z1799⟩,(R Z2781 u114 114),(R Z4875 u127 127)⟩,⟨⟨(R Z985 u81 81),Z6244,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u119 Z2015 119),(R Z7651 u98 98),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3113,Z5363⟩,⟨⟨(R u119 Z1178 119),Z6492,(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u48 Z2247 48),Z3437,Z5579⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5811,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1533 32),(R (R Z6936 u70 70) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2605 113),Z3830⟩,⟨⟨Z658,(R Z6047 u70 70),Z658,Z658⟩,⟨Z1834,(R (R (R Z7249 u10 10) u74 74) u98 98),Z1834,Z1834⟩,(R Z2864 u55 55),Z5104⟩,⟨⟨Z1024,Z6304,Z1024,Z1024⟩,⟨(R u112 Z2061 112),(R Z7762 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3158,(R Z5407 u127 127)⟩,⟨⟨(R u96 Z1229 96),Z6584,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2304,Z3514,(R Z5679 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5714,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,Z6688,Z1351,Z1351⟩,Z2346,Z3632⟩,⟨⟨Z379,Z5854,Z379,Z379⟩,⟨(R u96 Z1601 96),(R Z7058 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2680 u114 114),Z3876⟩,⟨⟨Z764,Z6124,Z764,Z764⟩,⟨Z1922,Z7364,Z1922,Z1922⟩,Z2999,Z5205⟩,⟨⟨Z1077,Z6372,Z1077,Z1077⟩,(R Z2162 u10 10),(R u48 (R u32 Z3283 32) 48),Z5473⟩⟩,⟨⟨⟨Z176,Z5750,Z176,Z176⟩,⟨(R u32 Z1420 32),(R Z6796 u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2403 48),Z3703⟩,⟨⟨Z547,(R Z5871 u127 127),Z547,Z547⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7185 u10 10) u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2725 113),Z4804⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z6193 u10 10) u74 74) u98 98),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1975 u70 70) u98 98),Z7492,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z3061,Z5313⟩,⟨⟨Z1126,Z6432,Z1126,Z1126⟩,Z2217,Z3388,(R Z5508 u127 127)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5780,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1502,(R (R (R (R Z6907 u10 10) u70 70) u74 74) u98 98),Z1502,Z1502⟩,(R u112 Z2481 112),Z3769⟩,⟨⟨(R Z617 u74 74),Z6008,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1813,(R (R Z7221 u10 10) u74 74),Z1813,Z1813⟩,(R u119 Z2829 119),(R Z4900 u127 127)⟩,⟨⟨Z992,Z6266,Z992,Z992⟩,⟨Z2021,Z7668,Z2021,Z2021⟩,Z3120,Z5374⟩,⟨⟨(R u119 Z1190 119),(R Z6536 u98 98),(R u119 Z1190 119),(R u119 Z1190 119)⟩,(R u48 Z2261 48),Z3456,(R Z5585 u127 127)⟩⟩,⟨⟨⟨Z333,(R Z5815 u127 127),Z333,Z333⟩,⟨(R u96 Z1547 96),(R (R Z6949 u70 70) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2615 113),Z3848⟩,⟨⟨(R Z666 u73 73),(R (R Z6062 u70 70) u98 98),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1865 u98 98),(R (R (R Z7254 u10 10) u74 74) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u119 Z2869 119),Z5143⟩,⟨⟨Z1029,Z6314,Z1029,Z1029⟩,⟨(R u112 Z2073 112),Z7801,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3181,Z5413⟩,⟨⟨(R u96 Z1241 96),Z6604,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2313,Z3524,(R Z5692 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5698,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6628,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2328,Z3578⟩,⟨⟨Z345,(R Z5827 u127 127),Z345,Z345⟩,⟨(R u96 Z1560 96),(R (R Z6993 u70 70) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2646,Z3857⟩,⟨⟨Z695,(R Z6076 u70 70),Z695,Z695⟩,⟨Z1873,(R (R Z7267 u10 10) u74 74),Z1873,Z1873⟩,Z2959,Z5167⟩,⟨⟨Z1040,Z6328,Z1040,Z1040⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3206,Z5420⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5734,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,(R (R Z6721 u70 70) u98 98),Z1380,Z1380⟩,(R u48 Z2362 48),Z3649⟩,⟨⟨(R Z405 u70 70),(R Z5859 u127 127),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1634 32),Z7079,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u49 Z2698 49),Z3885⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6152,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1931,Z7417,Z1931,Z1931⟩,(R (R Z3020 u51 51) u57 57),Z5255⟩,⟨⟨(R Z1093 u81 81),Z6384,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z2187 u74 74) u98 98),Z3320,(R Z5480 u127 127)⟩⟩,⟨⟨⟨Z187,Z5759,Z187,Z187⟩,⟨(R u96 Z1444 96),Z6849,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2411 48),Z3721⟩,⟨⟨Z558,(R Z5956 u70 70),Z558,Z558⟩,⟨Z1770,(R (R Z7197 u10 10) u74 74),Z1770,Z1770⟩,Z2750,Z4846⟩,⟨⟨Z941,(R (R Z6208 u10 10) u74 74),Z941,Z941⟩,⟨Z1988,(R Z7525 u98 98),Z1988,Z1988⟩,Z3101,Z5337⟩,⟨⟨Z1143,Z6460,Z1143,Z1143⟩,Z2231,Z3424,Z5547⟩⟩,⟨⟨⟨(R u2 Z265 2),(R Z5788 u127 127),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u89 Z1509 89),(R (R (R Z6912 u10 10) u70 70) u74 74),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u113 Z2511 113),Z3800⟩,⟨⟨Z634,(R Z6032 u70 70),Z634,Z634⟩,⟨Z1820,(R (R Z7230 u10 10) u74 74),Z1820,Z1820⟩,(R (R u119 Z2837 119) u127 127),(R Z5001 u127 127)⟩,⟨⟨Z1005,Z6288,Z1005,Z1005⟩,⟨(R u48 Z2039 48),(R Z7742 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3141,(R Z5381 u127 127)⟩,⟨⟨(R u32 Z1209 32),(R Z6560 u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2279 112),Z3488,Z5645⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z5704 u127 127),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1329 u25 25),Z6652,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2339,Z3595⟩,⟨⟨Z351,(R Z5834 u127 127),Z351,Z351⟩,⟨(R u32 Z1577 32),(R Z7002 u70 70),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z2650 u50 50) u51 51),Z3862⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6096 u70 70),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1899,(R (R Z7284 u10 10) u74 74),Z1899,Z1899⟩,(R (R Z2970 u50 50) u57 57),Z5188⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6348,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R (R Z2133 u73 73) u121 121),Z3223,Z5429⟩⟩,⟨⟨⟨(R u2 Z153 2),(R Z5742 u127 127),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u89 Z1398 89),(R (R Z6750 u10 10) u74 74),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2377 112),Z3668⟩,⟨⟨Z522,Z5863,Z522,Z522⟩,⟨(R u96 Z1651 96),(R Z7130 u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2712 113),(R Z4720 u127 127)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6172 u10 10) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1943,(R Z7446 u98 98),Z1943,Z1943⟩,Z3045,Z5280⟩,⟨⟨Z1101,Z6402,Z1101,Z1101⟩,Z2197,Z3331,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5765,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1451 96),(R Z6888 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2471 48),Z3760⟩,⟨⟨(R Z564 u73 73),Z5976,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z7205 u10 10) u74 74) u98 98),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2757 u50 50),Z4862⟩,⟨⟨Z967,(R (R Z6228 u10 10) u74 74),Z967,Z967⟩,⟨(R Z2002 u55 55),Z7600,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3107,Z5359⟩,⟨⟨Z1149,Z6476,Z1149,Z1149⟩,Z2239,Z3433,Z5574⟩⟩,⟨⟨⟨Z308,Z5807,Z308,Z308⟩,⟨(R u32 Z1520 32),(R Z6923 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 (R u113 Z2602 113) 119),Z3827⟩,⟨⟨Z652,(R Z6042 u70 70),Z652,Z652⟩,⟨Z1826,(R (R Z7235 u10 10) u74 74),Z1826,Z1826⟩,Z2852,(R Z5056 u127 127)⟩,⟨⟨Z1018,Z6296,Z1018,Z1018⟩,⟨(R u48 Z2048 48),(R Z7748 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3154 u121 121) u127 127),Z5394⟩,⟨⟨(R u32 Z1218 32),Z6576,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2286 112),Z3505,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u89 Z1338 89),Z6672,(R u89 Z1338 89),(R u89 Z1338 89)⟩,Z2343,Z3617⟩,⟨⟨Z366,(R Z5849 u127 127),Z366,Z366⟩,⟨(R u32 Z1582 32),(R (R Z7044 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2675 u114 114),Z3869⟩,⟨⟨Z747,Z6112,Z747,Z747⟩,⟨Z1912,(R Z7353 u98 98),Z1912,Z1912⟩,(R (R Z2996 u114 114) u121 121),Z5196⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6365,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2138,Z3264,Z5459⟩⟩,⟨⟨⟨Z172,Z5747,Z172,Z172⟩,⟨(R u89 Z1402 89),Z6770,(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u112 Z2387 112),Z3684⟩,⟨⟨Z543,(R Z5868 u127 127),Z543,Z543⟩,⟨(R u96 Z1658 96),(R (R (R Z7178 u10 10) u74 74) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u119 (R u113 Z2719 113) 119),Z4784⟩,⟨⟨Z894,(R (R Z6182 u10 10) u74 74),Z894,Z894⟩,⟨(R (R Z1972 u70 70) u98 98),Z7455,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R (R Z3051 u121 121) u127 127),Z5308⟩,⟨⟨Z1114,Z6420,Z1114,Z1114⟩,Z2205,Z3339,Z5504⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5777,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1489 u25 25),(R (R (R Z6903 u10 10) u70 70) u74 74),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2477 112),Z3764⟩,⟨⟨(R Z612 u74 74),Z5996,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1800,(R (R (R Z7217 u10 10) u74 74) u98 98),Z1800,Z1800⟩,(R Z2782 u114 114),Z4889⟩,⟨⟨(R Z986 u81 81),Z6248,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z2016,Z7660,Z2016,Z2016⟩,Z3114,Z5369⟩,⟨⟨(R u119 Z1181 119),(R Z6533 u98 98),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u48 Z2248 48),Z3445,Z5581⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5812,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1534 32),(R Z6937 u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u113 Z2612 113) 119),Z3831⟩,⟨⟨Z659,(R Z6048 u70 70),Z659,Z659⟩,⟨Z1851,(R (R (R Z7250 u10 10) u74 74) u98 98),Z1851,Z1851⟩,(R Z2865 u55 55),Z5110⟩,⟨⟨Z1025,(R Z6309 u98 98),Z1025,Z1025⟩,⟨(R u112 Z2064 112),Z7797,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3163,Z5408⟩,⟨⟨(R u96 Z1232 96),Z6592,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2306,Z3519,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5717,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1359 u74 74),Z6704,(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2347,Z3639⟩,⟨⟨Z385,Z5855,Z385,Z385⟩,⟨(R u96 Z1603 96),Z7068,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2681,Z3878⟩,⟨⟨Z773,(R Z6132 u98 98),Z773,Z773⟩,⟨Z1923,(R Z7401 u98 98),Z1923,Z1923⟩,Z3005,Z5208⟩,⟨⟨Z1082,Z6376,Z1082,Z1082⟩,(R Z2183 u98 98),(R u48 (R u32 Z3284 32) 48),Z5476⟩⟩,⟨⟨⟨Z177,(R Z5752 u127 127),Z177,Z177⟩,⟨(R u32 Z1426 32),Z6797,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2404 48),Z3704⟩,⟨⟨Z548,(R Z5872 u127 127),Z548,Z548⟩,⟨Z1723,(R (R Z7189 u10 10) u74 74),Z1723,Z1723⟩,(R u113 Z2726 113),Z4808⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z6194 u10 10) u74 74) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1976 u70 70) u98 98),Z7494,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z3075,Z5316⟩,⟨⟨Z1128,Z6440,Z1128,Z1128⟩,Z2223,Z3393,Z5526⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5784,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u89 Z1503 89),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2482 112),Z3771⟩,⟨⟨Z618,Z6012,Z618,Z618⟩,⟨Z1814,(R (R Z7222 u10 10) u74 74),Z1814,Z1814⟩,(R u119 Z2832 119),(R Z4903 u127 127)⟩,⟨⟨Z993,Z6268,Z993,Z993⟩,⟨(R u119 Z2022 119),Z7681,(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3121,Z5376⟩,⟨⟨(R u119 Z1192 119),(R Z6540 u98 98),(R u119 Z1192 119),(R u119 Z1192 119)⟩,(R u112 Z2269 112),Z3460,(R Z5597 u127 127)⟩⟩,⟨⟨⟨Z340,(R Z5816 u127 127),Z340,Z340⟩,⟨(R u96 Z1549 96),(R Z6950 u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2616 113),Z3852⟩,⟨⟨(R Z667 u73 73),(R (R Z6064 u70 70) u98 98),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z1866 u98 98),(R (R (R Z7255 u10 10) u74 74) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u119 Z2873 119),(R Z5147 u127 127)⟩,⟨⟨Z1030,Z6315,Z1030,Z1030⟩,⟨(R u112 Z2074 112),Z7811,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3184,(R Z5414 u127 127)⟩,⟨⟨(R u96 Z1245 96),Z6608,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2314,Z3525,Z5693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R Z5701 u127 127),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6632,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2332,Z3589⟩,⟨⟨Z348,Z5828,Z348,Z348⟩,⟨(R u32 Z1573 32),(R (R Z6994 u70 70) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2647,Z3859⟩,⟨⟨(R Z697 u10 10),(R Z6080 u70 70),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7271 u10 10) u74 74),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2962,Z5179⟩,⟨⟨Z1041,Z6332,Z1041,Z1041⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3207,Z5422⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1381 u25 25),Z6734,(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u48 Z2364 48),Z3651⟩,⟨⟨Z512,Z5860,Z512,Z512⟩,⟨(R u32 Z1642 32),(R Z7085 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2699 49),(R Z4512 u127 127)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6160,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1932,Z7418,Z1932,Z1932⟩,(R (R Z3021 u51 51) u57 57),(R Z5267 u127 127)⟩,⟨⟨(R Z1094 u81 81),Z6396,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z2188 u74 74) u98 98),Z3322,Z5483⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5760 u127 127),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1445 96),Z6853,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2429 112),Z3756⟩,⟨⟨(R Z560 u73 73),Z5960,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7199 u10 10) u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2754,(R Z4848 u127 127)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z6212 u10 10) u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1990,Z7533,Z1990,Z1990⟩,Z3103,Z5353⟩,⟨⟨(R Z1145 u70 70),Z6464,(R Z1145 u70 70),(R Z1145 u70 70)⟩,Z2236,Z3427,Z5548⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5791,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u89 Z1510 89),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u113 Z2513 113),Z3810⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z6034 u10 10) u70 70) u74 74),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1821,(R (R Z7231 u10 10) u74 74),Z1821,Z1821⟩,(R (R u119 Z2838 119) u127 127),(R Z5028 u127 127)⟩,⟨⟨Z1015,Z6292,Z1015,Z1015⟩,⟨(R u48 Z2041 48),(R Z7743 u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3151,(R Z5389 u127 127)⟩,⟨⟨(R u32 Z1210 32),(R Z6564 u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2280 112),Z3489,(R Z5649 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5705,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6656,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2340,Z3613⟩,⟨⟨Z352,(R Z5836 u127 127),Z352,Z352⟩,⟨(R u32 Z1578 32),(R Z7017 u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2651 u50 50) u51 51),Z3863⟩,⟨⟨Z724,(R Z6100 u70 70),Z724,Z724⟩,⟨Z1901,(R Z7310 u98 98),Z1901,Z1901⟩,(R (R Z2971 u50 50) u57 57),(R Z5189 u127 127)⟩,⟨⟨(R Z1064 u17 17),Z6352,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R (R Z2134 u73 73) u121 121),Z3224,Z5448⟩⟩,⟨⟨⟨Z158,Z5743,Z158,Z158⟩,⟨(R u89 Z1399 89),(R (R (R Z6754 u10 10) u74 74) u98 98),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2378 112),Z3670⟩,⟨⟨Z531,Z5864,Z531,Z531⟩,⟨(R u96 Z1654 96),(R Z7131 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2713 113),(R Z4732 u127 127)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6176 u10 10) u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1950,(R Z7448 u98 98),Z1950,Z1950⟩,(R (R Z3046 u121 121) u127 127),Z5298⟩,⟨⟨Z1102,Z6404,Z1102,Z1102⟩,Z2201,Z3333,Z5499⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5774,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1457 96),(R Z6894 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2472 112),Z3761⟩,⟨⟨(R Z588 u10 10),Z5980,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1796,(R (R Z7206 u10 10) u74 74),Z1796,Z1796⟩,(R Z2759 u50 50),Z4865⟩,⟨⟨Z968,(R (R Z6232 u10 10) u74 74),Z968,Z968⟩,⟨(R u119 Z2009 119),Z7624,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3108,Z5360⟩,⟨⟨Z1159,Z6484,Z1159,Z1159⟩,Z2240,Z3434,(R Z5576 u127 127)⟩⟩,⟨⟨⟨Z309,Z5808,Z309,Z309⟩,⟨(R u32 Z1523 32),(R Z6932 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2603 113),Z3828⟩,⟨⟨Z653,(R Z6044 u70 70),Z653,Z653⟩,⟨Z1828,(R (R Z7236 u10 10) u74 74),Z1828,Z1828⟩,Z2853,(R Z5072 u127 127)⟩,⟨⟨Z1019,Z6297,Z1019,Z1019⟩,⟨(R u48 Z2050 48),(R Z7749 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3156 u121 121),Z5404⟩,⟨⟨(R u32 Z1219 32),Z6578,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2295,Z3506,(R Z5671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5711,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u89 Z1342 89),Z6680,(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2344,Z3618⟩,⟨⟨Z377,(R Z5852 u127 127),Z377,Z377⟩,⟨(R u96 Z1599 96),(R (R Z7050 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2676 u114 114),Z3874⟩,⟨⟨Z748,Z6116,Z748,Z748⟩,⟨Z1919,(R Z7354 u98 98),Z1919,Z1919⟩,(R (R Z2997 u114 114) u121 121),Z5198⟩,⟨⟨Z1070,Z6367,Z1070,Z1070⟩,Z2144,(R u48 (R u32 Z3274 32) 48),Z5462⟩⟩,⟨⟨⟨Z174,Z5748,Z174,Z174⟩,⟨Z1411,Z6784,Z1411,Z1411⟩,(R u112 Z2388 112),Z3699⟩,⟨⟨Z544,Z5869,Z544,Z544⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7179 u10 10) u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u119 (R u113 Z2720 113) 119),Z4793⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6184 u10 10) u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1973 u70 70) u98 98),Z7458,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,Z3054,(R Z5309 u127 127)⟩,⟨⟨Z1121,Z6424,Z1121,Z1121⟩,Z2209,Z3341,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5778 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1498 89),(R (R (R Z6904 u10 10) u70 70) u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2478 112),Z3765⟩,⟨⟨(R Z614 u74 74),Z6000,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1809,(R (R Z7218 u10 10) u74 74),Z1809,Z1809⟩,(R Z2783 u114 114),Z4896⟩,⟨⟨(R Z988 u81 81),Z6258,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u119 Z2019 119),Z7662,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3115,Z5370⟩,⟨⟨(R u119 Z1187 119),(R Z6534 u98 98),(R u119 Z1187 119),(R u119 Z1187 119)⟩,(R u48 Z2254 48),Z3447,Z5582⟩⟩,⟨⟨⟨Z329,(R Z5813 u127 127),Z329,Z329⟩,⟨(R u32 Z1535 32),(R Z6940 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u119 (R u113 Z2613 113) 119),Z3842⟩,⟨⟨Z660,(R Z6052 u70 70),Z660,Z660⟩,⟨Z1853,(R (R (R Z7251 u10 10) u74 74) u98 98),Z1853,Z1853⟩,Z2866,(R Z5137 u127 127)⟩,⟨⟨Z1027,(R Z6312 u98 98),Z1027,Z1027⟩,⟨(R u112 Z2065 112),Z7798,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3166,Z5409⟩,⟨⟨(R u96 Z1235 96),Z6596,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2309,Z3521,Z5683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5721,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,Z6712,Z1360,Z1360⟩,(R u48 Z2350 48),Z3642⟩,⟨⟨Z386,(R Z5856 u127 127),Z386,Z386⟩,⟨(R u96 Z1604 96),(R Z7072 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u49 Z2686 49),Z3880⟩,⟨⟨Z774,Z6136,Z774,Z774⟩,⟨Z1924,Z7402,Z1924,Z1924⟩,Z3006,Z5213⟩,⟨⟨(R Z1089 u81 81),Z6377,(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R (R Z2184 u74 74) u98 98),(R u112 (R u96 Z3306 96) 112),Z5477⟩⟩,⟨⟨⟨Z184,Z5756,Z184,Z184⟩,⟨(R u32 Z1431 32),(R Z6808 u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2405 48),Z3706⟩,⟨⟨Z555,(R Z5914 u98 98),Z555,Z555⟩,⟨(R u2 Z1727 2),(R (R Z7190 u10 10) u74 74),(R u2 Z1727 2),(R u2 Z1727 2)⟩,Z2734,(R Z4812 u127 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z6195 u10 10) u74 74) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1977,Z7496,Z1977,Z1977⟩,Z3077,Z5325⟩,⟨⟨Z1134,Z6444,Z1134,Z1134⟩,Z2226,Z3394,Z5529⟩⟩,⟨⟨⟨Z261,(R Z5785 u127 127),Z261,Z261⟩,⟨(R u89 Z1504 89),(R (R (R Z6909 u10 10) u70 70) u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2484 112),Z3773⟩,⟨⟨Z621,Z6020,Z621,Z621⟩,⟨Z1815,(R (R Z7226 u10 10) u74 74),Z1815,Z1815⟩,(R (R u119 Z2834 119) u127 127),Z4921⟩,⟨⟨Z999,Z6270,Z999,Z999⟩,⟨Z2025,(R Z7734 u98 98),Z2025,Z2025⟩,Z3125,Z5377⟩,⟨⟨(R u119 Z1193 119),(R Z6544 u98 98),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u112 Z2273 112),Z3464,Z5608⟩⟩,⟨⟨⟨Z341,Z5823,Z341,Z341⟩,⟨(R u96 Z1556 96),(R Z6952 u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2617 113),Z3854⟩,⟨⟨(R Z669 u73 73),(R Z6068 u70 70),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1869,(R (R (R Z7256 u10 10) u74 74) u98 98),Z1869,Z1869⟩,Z2892,Z5157⟩,⟨⟨Z1031,Z6316,Z1031,Z1031⟩,(R u112 Z2076 112),Z3189,Z5415⟩,⟨⟨(R u96 Z1247 96),Z6612,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2315,Z3533,Z5694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19834 ok19834)
