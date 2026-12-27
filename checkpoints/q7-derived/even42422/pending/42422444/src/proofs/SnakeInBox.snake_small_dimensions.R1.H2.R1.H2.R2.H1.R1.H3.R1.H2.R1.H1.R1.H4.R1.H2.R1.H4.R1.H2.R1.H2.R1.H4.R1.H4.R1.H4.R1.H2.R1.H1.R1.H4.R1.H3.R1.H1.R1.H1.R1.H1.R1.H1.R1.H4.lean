import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30304 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3539313) (lf 1071964470836346948) (lf 2113540)) (node (lf 29140078338053) (lf 963883580894396494) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747322053) (lf 1157536164036034568) (lf 117111747322053) (lf 117111747322053)) (node (lf 16174915757) (lf 8560199052099731406856) (lf 16174915757) (lf 16174915757))) (node (node (lf 918828891648401546) (lf 783715955561054232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390243469) (lf 6641539514444890226704) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 81372517908500) (lf 13758980237) (lf 13758980237)) (node (lf 2080986) (lf 891790796242894862) (lf 2080986) (lf 2080986))) (node (node (lf 117110136348821) (lf 954870333990141982) (lf 117110136348821) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 6715326497336932417564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 1044926379994693665) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 82468875354134) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 107214061666350) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074909) (lf 7600878300367170224158) (lf 4094074909) (lf 4094074909)) (node (lf 995415378645057692) (lf 6051162634893771505672) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473729) (lf 891803990382428198) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 819750800968704162) (lf 981902377450422358) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1646665) (lf 738678858970333196) (lf 1646665) (lf 1646665)) (node (lf 132507191861423) (lf 738667308058443788) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113810124972175) (lf 89620399226904) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585067) (lf 7895981161854204739600) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300559) (lf 82472029798422) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718431) (lf 909805195557945358) (lf 17114718431) (lf 17114718431))) (node (node (lf 100615985504407) (lf 900812295390167080) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 7895981168451274506268) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 10805198890) (lf 5973401685) (lf 5973401685)) (node (lf 3408159) (lf 738675006787321882) (lf 3408159) (lf 3408159))) (node (node (lf 103914386186381) (lf 918834390481076278) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309023) (lf 7600842277067709333544) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 8781289765007005958152) (lf 17114587351) (lf 17114587351)) (node (lf 3424585) (lf 7453376409769309945894) (lf 3424585) (lf 3424585)))) (node (node (node (lf 109961364504713) (lf 878294295977984016) (lf 109961364504713) (lf 109961364504713)) (node (lf 97318121824421) (lf 1144046259834699888) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 725162012908371982) (lf 128107668906121) (lf 128107668906121)) (node (lf 16174948529) (lf 7453376395475658784780) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 927831143905607708) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1071961176731410574) (lf 6862891440528599253016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 90163309215777) (lf 5436465225) (lf 5436465225)) (node (lf 3260675) (lf 882786895388885012) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 1144006675268616232) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 7527172387765978988572) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 130852689133618) (lf 16711885001) (lf 16711885001)) (node (lf 3326247) (lf 747687700915863588) (lf 3326247) (lf 3326247))) (node (node (lf 86441664234464075638292494) (lf 981891933633462330) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499745) (lf 9150485876150976970798) (lf 499745) (lf 499745)) (node (lf 2105567) (lf 738665108498317320) (lf 2105567) (lf 2105567)) (node (lf 3277139) (lf 891820483057057834) (lf 3277139) (lf 3277139)))) (node (node (node (lf 42334217674757) (lf 963859940119330832) (lf 42334217674757) (lf 42334217674757)) (node (lf 6789194545579406164104) (lf 5829873768000938803216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 927853687049044106) (lf 1157533965415399438) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16644751542) (lf 8781325797102559870990) (lf 16644751542) (lf 16644751542))) (node (node (lf 1220629) (lf 878294296917508126) (lf 1220629) (lf 1220629)) (node (lf 11879702673) (lf 7379409281792660979736) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 91270269976614) (lf 16174948553) (lf 16174948553)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301))) (node (node (lf 1270064574955225115) (lf 819750800632234030) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1531963) (lf 7379472335485979164702) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1044943976006484038) (lf 6241869909) (lf 6241869909)) (node (lf 3195187) (lf 90165456814116) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843072142) (lf 109962102538312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105529) (lf 91270270689318) (lf 2105529) (lf 2105529)) (node (lf 66528037642281) (lf 882780298319052808) (lf 66528037642281) (lf 66528037642281)) (node (lf 3514795) (lf 1071964470836232242) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1071965570347974726) (lf 1335443)) (node (lf 1315079681447600132) (lf 1117005968225271886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 116561924366530) (lf 1044923633363648520) (lf 116561924366530) (lf 116561924366530)) (node (lf 1671340) (lf 639588116256112652) (lf 1671340) (lf 1671340))) (node (node (lf 25840603766799) (lf 837759151089598488) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992677) (lf 7600770206279531741200) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 81369363652628) (lf 14832738501) (lf 14832738501)) (node (lf 17047437498) (lf 891790796242960398) (lf 17047437498) (lf 17047437498))) (node (node (lf 954862087519248530) (lf 981891931754414110) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416622757) (lf 7822131141761518780444) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 1157555957258895398) (lf 1761367) (lf 1761367)) (node (lf 3424537) (lf 891795194289471510) (lf 3424537) (lf 3424537))) (node (node (lf 8043618172539944263826) (lf 900827139937992756) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107741) (lf 7527109338470707314718) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 7305541231908302716936) (lf 6376087583) (lf 6376087583)) (node (lf 3178821) (lf 1071947978161602598) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 117658683932758) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 882782497342234636) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436039342) (lf 76969169731596) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 113811198697611) (lf 756694358065217564) (lf 113811198697611) (lf 113811198697611)) (node (lf 61026049777679) (lf 7600842263873569800208) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 88521021145114) (lf 113813078204559) (lf 113813078204559)) (node (lf 1056895) (lf 8781695092272004923406) (lf 1056895) (lf 1056895))) (node (node (lf 118209782210711) (lf 927848736896958504) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639143) (lf 7600842270470639566876) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 130852689133610) (lf 5973385289) (lf 5973385289)) (node (lf 3522847) (lf 882790193923768346) (lf 3522847) (lf 3522847))) (node (node (lf 121506572181645) (lf 954870335600754742) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325111) (lf 819747499480105000) (lf 12819325111) (lf 12819325111)) (node (lf 17114587295) (lf 666607517144612872) (lf 17114587295) (lf 17114587295)) (node (lf 3195211) (lf 909818389697478694) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597722763) (lf 878297594512916496) (lf 9597722763) (lf 9597722763)) (node (lf 97318121824393) (lf 139651063988348) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 738678859104550926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16711852213) (lf 8781559983183671934988) (lf 16711852213) (lf 16711852213))) (node (node (lf 97316511015049) (lf 963859940924637212) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719405) (lf 7822122132363240767512) (lf 3288719405) (lf 3288719405)) (node (lf 7583965261) (lf 882795697723179044) (lf 7583965261) (lf 7583965261)) (node (lf 3350935) (lf 1044916484390141972) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 900814494413422636) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639529) (lf 927827293467426844) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 909834887673495620) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 747687703600218148) (lf 3522857) (lf 3522857))) (node (node (lf 87421577519247) (lf 918844286085726280) (lf 87421577519247) (lf 87421577519247)) (node (lf 96718788214909369626001440) (lf 9150666020136072118318) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 7453223270889304653832) (lf 2105565) (lf 2105565)) (node (lf 3539285) (lf 909835981346619434) (lf 3539285) (lf 3539285)))) (node (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 86321394720907) (lf 86321394720907)) (node (lf 8560118009301034123400) (lf 6862891436130552741904) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535388921925) (lf 78070828769294) (lf 44535388921925) (lf 44535388921925)) (node (lf 1693423836756377656) (lf 738668409717555214) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 29138736029701) (lf 878297595452440606) (lf 29138736029701) (lf 29138736029701)) (node (lf 16174686381) (lf 8855148807692109463576) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 91268122558502) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 7453223278585886048278) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769739) (lf 918841538044854318) (lf 87421711769739) (lf 87421711769739)) (node (lf 32439015923739) (lf 7895981169550786134046) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 1157555959406379078) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 882795692421578788) (lf 3391797) (lf 3391797))) (node (node (lf 270361) (lf 927853684363739212) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 725160912994074632) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098088) (lf 891787497708077064) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3309929) (lf 1071965570347876402) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 8781695125257353756746) (lf 1409359877)) (node (lf 98967322140834) (lf 963886881576763476) (lf 98967322140834) (lf 98967322140834)) (node (lf 179225630408775) (lf 639588115115261964) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826572574767) (lf 666609713483513868) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215997190170869775) (lf 927831143637172248) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1433647) (lf 711647914283483152) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 88520752709654) (lf 1695823) (lf 1695823)) (node (lf 1711438235534327868) (lf 1071934784022134798) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 47832447000599) (lf 107212987924510) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058197) (lf 711654511353249820) (lf 12685058197) (lf 12685058197)) (node (lf 12617996333166656798742) (lf 17247387690) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3277083) (lf 7305793441184017317910) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 954870335466537012) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 7896107270340352737310) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 6051171642093026263048) (lf 8523604047) (lf 8523604047)) (node (lf 3342661) (lf 91264968441894) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143287027277828) (lf 3539327) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 57727112241189) (lf 1080983768276009050) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 88520081948684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577380161132323012656) (lf 891789696731332620) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837190414786698) (lf 878297595318222876) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 131403519221903) (lf 7600977371862391160848) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 891801247240732698) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105599) (lf 738671706104954900) (lf 2105599) (lf 2105599))) (node (node (lf 963870386419859607) (lf 963877533915988008) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292311) (lf 9371729701549977747484) (lf 12819292311) (lf 12819292311)) (node (lf 8120901657) (lf 108856349179937) (lf 8120901657) (lf 8120901657)) (node (lf 3260709) (lf 1044919782925025306) (lf 3260709) (lf 3260709))) (node (node (lf 8117288054694580748428) (lf 1080963977066709046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292335) (lf 9371900844932887904296) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 7231799291609604079624) (lf 1056861) (lf 1056861)) (node (lf 3342667) (lf 1071947978161930278) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 837759150552727568) (lf 13624270987) (lf 13624270987)) (node (lf 128104447402121) (lf 6346364587667236257808) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081294923) (lf 141296773971982) (lf 50033081294923) (lf 50033081294923)) (node (lf 16644735156) (lf 666610815679496206) (lf 16644735156) (lf 16644735156))) (node (node (lf 114908697043081) (lf 1080953531236483100) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288703017) (lf 9150287705672744402968) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 909817295487451172) (lf 7583965201) (lf 7583965201)) (node (lf 3514795) (lf 891794095583313940) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 963877534184423468) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 6420223629252828135454) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287955625000986) (lf 1044942876494856260) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260715) (lf 882795691481841700) (lf 3260715) (lf 3260715))) (node (node (lf 122606218076303) (lf 954873083104755784) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 954863184882860086) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 747672308289945608) (lf 1777825) (lf 1777825)) (node (lf 3391835) (lf 1044946171204288554) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112710479093899) (lf 1144021517400522768) (lf 112710479093899) (lf 112710479093899)) (node (lf 163831125213227) (lf 7822122127965194256400) (lf 163831125213227) (lf 163831125213227)) (node (lf 12249052440094493409292) (lf 1157552657113350158) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2040025) (lf 7231871352502177021966) (lf 2040025) (lf 2040025))) (node (node (lf 10182981059645284720644) (lf 837759151492251678) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 32439284441139) (lf 6715371531134182948888) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 891803990382395425) (lf 1744981) (lf 1744981)) (node (lf 3408145) (lf 747680004871340054) (lf 3408145) (lf 3408145))) (node (node (lf 120407060603027) (lf 963865988708352046) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107355) (lf 7379481342685233922078) (lf 12685107355) (lf 12685107355)) (node (lf 6241755165) (lf 1044946175029739594) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 8560181053094384680996) (lf 3359035) (lf 3359035))) (node (node (lf 1319065) (lf 981896879892283468) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 747686057956655112) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803241) (lf 1071931485487251464) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309935) (lf 127550328815666) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 161631296618535) (lf 116559172304980) (lf 161631296618535) (lf 161631296618535)) (node (lf 963883583378350274) (lf 675616912134291468) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13503584177088541343790) (lf 666609716167868428) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 87420906365067) (lf 981874339165716504) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 6420241635954756255760) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 909809593067249686) (lf 61028197556239) (lf 61028197556239)) (node (lf 14093889002892771967038) (lf 8781532962685419290638) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1252047979033067543) (lf 878297596123529256) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 31339772796967) (lf 7895963154052764991516) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967038103) (lf 141300532297770) (lf 14967038103) (lf 14967038103)) (node (lf 3473693) (lf 909809593604456470) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663781805736230924) (lf 1116991674574110772) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 927828392979054622) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 7231763262812585050120) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 7453367402570055188518) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110511187435657) (lf 878287698908119056) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 1117024659922944112) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1071933684510367756) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194321) (lf 1071933684510507020) (lf 16175194321) (lf 16175194321))) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458745999) (lf 6346382606463792283672) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 141297579606042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3195139) (lf 747678907507195924) (lf 3195139) (lf 3195139))) (node (node (lf 31337759285257) (lf 1080971124227833896) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 7379535384781250838556) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 111059332055090) (lf 14564384921) (lf 14564384921)) (node (lf 3211559) (lf 8560181047596826542106) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 900827140340645946) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 7600878309163263246382) (lf 17114325167) (lf 17114325167)) (node (lf 106390194915959185433296928) (lf 8781325793804024987656) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359055) (lf 111055640870954) (lf 3359055) (lf 3359055)))) (node (node (node (lf 24740957921293) (lf 918841536031588368) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160357) (lf 7526956208386795044880) (lf 128105521160357) (lf 128105521160357)) (node (lf 181425459019851) (lf 882794047180668942) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711868599) (lf 675618012786769934) (lf 16711868599) (lf 16711868599))) (node (node (lf 7674638256168252833928) (lf 107212853706780) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583703081) (lf 6346391613663047041048) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 1044925284308811812) (lf 14027448465) (lf 14027448465)) (node (lf 3211529) (lf 8781559987581718446100) (lf 3211529) (lf 3211529))) (node (node (lf 50029859676187) (lf 94568939749420) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 7895963155152276619294) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 909835987185123398) (lf 14967070875) (lf 14967070875)) (node (lf 3506477) (lf 1044925280483098660) (lf 3506477) (lf 3506477))) (node (node (lf 7010483411371519295630) (lf 981894680869027912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 9150512912042392404040) (lf 1548449) (lf 1548449)) (node (lf 1597603) (lf 747672310437429256) (lf 1597603) (lf 1597603)) (node (lf 3408225) (lf 891820483057057842) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552868493) (lf 878288798956634136) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 9371648630159615164432) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980293) (lf 747686058761961492) (lf 13758980293) (lf 13758980293)) (node (lf 16711884985) (lf 8560036925811680657422) (lf 16711884985) (lf 16711884985))) (node (node (lf 99516339626131) (lf 918823944785068062) (lf 99516339626131) (lf 99516339626131)) (node (lf 1378133375436881971) (lf 7896107267041817853976) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564368581) (lf 909818394999078950) (lf 14564368581) (lf 14564368581)) (node (lf 3522833) (lf 8560036930209727168534) (lf 3522833) (lf 3522833))) (node (node (lf 102815008776339) (lf 1080959579020197934) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124085) (lf 783713204902936606) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 127554154201170) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 1071946878650302500) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 112163273277516) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 1157532865501102088) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136355549880488) (lf 8560172030501967134728) (lf 136355549880488) (lf 136355549880488)) (node (lf 3441009) (lf 891820483862380612) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 1204363) (lf 3252619) (lf 909835981883523142) (lf 1204363)) (node (lf 1315079681447624741) (lf 981897979403911246) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 954875284611965122) (lf 88519813513224) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1966284) (lf 1044909887320637448) (lf 1966284) (lf 1966284))) (node (node (lf 918828892453707914) (lf 878297595049787416) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686309) (lf 6862900443329807499280) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 891801246838079508) (lf 14027432133) (lf 14027432133)) (node (lf 2080954) (lf 909805195020812302) (lf 2080954) (lf 2080954))) (node (node (lf 810733705035423890) (lf 963859941058854942) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11363464596172608782356) (lf 7379409283991684235292) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14832803989) (lf 1044926383820439590) (lf 14832803989) (lf 14832803989)) (node (lf 3293463) (lf 1044917583901704214) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 1144009973803499566) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107765) (lf 8043600158137004769310) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 909818389160345638) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 95668787273890) (lf 1080981569252753494) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535120453701) (lf 747686058225090572) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773255855) (lf 738667310205927436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198713999) (lf 107212585271320) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026049810447) (lf 6715398548333900709904) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 738675003700289562) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718399) (lf 8560199055398266290190) (lf 17114718399) (lf 17114718399))) (node (node (lf 118208171548823) (lf 900827139132686376) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835947542) (lf 8855211860285916020764) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 5973401673) (lf 8657715242) (lf 5973401673) (lf 5973401673)) (node (lf 3440927) (lf 747682203894595610) (lf 3440927) (lf 3440927))) (node (node (lf 121506572230797) (lf 927841589735833654) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341879) (lf 8855220874082240544808) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 6124985639985762959368) (lf 14967038111) (lf 14967038111)) (node (lf 3490121) (lf 891803991187963942) (lf 3490121) (lf 3490121)))) (node (node (node (lf 109962438246537) (lf 774708755769425936) (lf 109962438246537) (lf 109962438246537)) (node (lf 101716168335525) (lf 136350381604984) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 693632410155433998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789224625) (lf 891789697536802828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 79724190736521) (lf 927848736091652124) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715618958) (lf 7379400274593406222360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965263) (lf 90170758414372) (lf 7583965263) (lf 7583965263)) (node (lf 3293443) (lf 891794094777843732) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 810742501865848876) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 7600977378459460927516) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 891820483057057825) (lf 14564270233) (lf 14564270233)) (node (lf 3375401) (lf 747687701452734500) (lf 3375401) (lf 3375401))) (node (node (lf 86441664369572614550798358) (lf 1080966176089964602) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056829) (lf 9371846805035894243374) (lf 1056829) (lf 1056829)) (node (lf 1826977) (lf 738665109035188232) (lf 1826977) (lf 1826977)) (node (lf 3342675) (lf 909834881834975274) (lf 3342675) (lf 3342675)))) (node (node (node (lf 42334217805837) (lf 963877532305375248) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009301034123428) (lf 6198808649475800924176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981896882577490058) (lf 909805195020738574) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17047404726) (lf 693632413443768334) (lf 17047404726) (lf 17047404726))) (node (node (lf 15944596496389) (lf 774708756708950046) (lf 15944596496389) (lf 15944596496389)) (node (lf 16174686383) (lf 7526983234382605828120) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 141298384584742) (lf 14027399313) (lf 14027399313)) (node (lf 3293453) (lf 738672805079711766) (lf 3293453) (lf 3293453))) (node (node (lf 1270064576834273307) (lf 900815593925050414) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 33539064422427) (lf 7527046288075924013086) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869901) (lf 1157552660871446598) (lf 6241869901) (lf 6241869901)) (node (lf 3277107) (lf 1044925280483164196) (lf 3277107) (lf 3277107))) (node (node (lf 1318945) (lf 109964250021960) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 10805583914) (lf 1450145) (lf 1450145)) (node (lf 62129453998121) (lf 74772293959688) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539297) (lf 909835981346619442) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 8781695123058330501190) (lf 1597587)) (node (lf 99517413531813) (lf 113260637421646) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1044909888998539272) (lf 1630279) (lf 1630279)) (node (lf 16107798700) (lf 639588118403596300) (lf 16107798700) (lf 16107798700))) (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 11611185293) (lf 7822131135164449013776) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 88520618819604) (lf 13758931085) (lf 13758931085)) (node (lf 208915800236124) (lf 909805195020877838) (lf 208915800236124) (lf 208915800236124))) (node (node (lf 1237015) (lf 1080953531370700830) (lf 1237015) (lf 1237015)) (node (lf 12416622741) (lf 7895918118056491204636) (lf 12416622741) (lf 12416622741)) (node (lf 47834326425623) (lf 3355787297) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 909809593067388950) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539944263818) (lf 918833290969448500) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 7822257243650597011486) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 630578720125583368) (lf 6376054863) (lf 6376054863)) (node (lf 3195205) (lf 882796790993535014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 117660831416406) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 891801246301208588) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144046262788145326) (lf 882782497342308364) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113811198828687) (lf 774708756574732316) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 819734305340571664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 88521021210650) (lf 131405532717199) (lf 131405532717199)) (node (lf 1056893) (lf 675621311321653268) (lf 1056893) (lf 1056893))) (node (node (lf 819742003801809042) (lf 954855490918711336) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639127) (lf 7895990175650529263644) (lf 12416639127) (lf 12416639127)) (node (lf 5973385241) (lf 141303216980010) (lf 5973385241) (lf 5973385241)) (node (lf 3178789) (lf 891797393312727066) (lf 3178789) (lf 3178789))) (node (node (lf 121508719730837) (lf 963870386754863158) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325103) (lf 7600959370658021179432) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 6051207670890045292552) (lf 778333) (lf 778333)) (node (lf 3244363) (lf 8560199068592405823526) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10403029131) (lf 810737552788455440) (lf 10403029131) (lf 10403029131)) (node (lf 128104984289447) (lf 5756068777307456864272) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 747686058359308302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2031828) (lf 1044912086343893004) (lf 2031828) (lf 2031828))) (node (node (lf 114908697059465) (lf 963877533110681628) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288719401) (lf 7895909108658213191704) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 891802896977936420) (lf 5436448785) (lf 5436448785)) (node (lf 3416479) (lf 1071938082557018132) (lf 3416479) (lf 3416479))) (node (node (lf 119307280490633) (lf 927848737165393964) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639513) (lf 954848891231698972) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 1157536168062566468) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 8560036937906308562980) (lf 3162411) (lf 3162411))) (node (node (lf 105014032031895) (lf 918844288233209928) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564861) (lf 7896107283534492270646) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 738665111182671880) (lf 1810593) (lf 1810593)) (node (lf 3359063) (lf 108857154650154) (lf 3359063) (lf 3359063)))) (node (node (node (lf 95117487743115) (lf 1116982327450206224) (lf 95117487743115) (lf 95117487743115)) (node (lf 8560118009301034107016) (lf 7379400270195359711248) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 51132458688581) (lf 88520216166414) (lf 51132458688581) (lf 51132458688581)) (node (lf 13872528070709319761976) (lf 8560027918612425900046) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879653521) (lf 9371657641756916432920) (lf 11879653521) (lf 11879653521)) (node (lf 6107603027) (lf 882796790993436705) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 738672807764066326) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 927837191689322542) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051498) (lf 8043555122140730982430) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8389369941) (lf 111056177938465) (lf 8389369941) (lf 8389369941)) (node (lf 3424565) (lf 8560172045895129923620) (lf 3424565) (lf 3424565))) (node (node (lf 270353) (lf 927853686511222860) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 725164211529007112) (lf 1630403) (lf 1630403)) (node (lf 1621357445551554600) (lf 909801896485994504) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211631) (lf 111056177938482) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 1071984262045827154) (lf 2483101701)) (node (lf 98967590576290) (lf 981901277938794580) (lf 98967590576290) (lf 98967590576290)) (node (lf 179226167279687) (lf 725157614727577612) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129856700463) (lf 666609714020384780) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1216014782356914191) (lf 927848735823216664) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 26941189349415) (lf 6346436645261274316816) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 88520752775190) (lf 44535523106831) (lf 44535523106831)) (node (lf 1711438235534327868) (lf 7453367389375915655182) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 47832447049751) (lf 1144003926154002462) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148056213) (lf 9371657643955939688476) (lf 12148056213) (lf 12148056213)) (node (lf 14564384967) (lf 107762944606250) (lf 14564384967) (lf 14564384967)) (node (lf 3375389) (lf 882787995840184342) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 963869287243235380) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 900806795214782494) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 6124958618387998687240) (lf 6375989279) (lf 6375989279)) (node (lf 3162439) (lf 1044926379994791974) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083120300036) (lf 734170311808974864) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 57727112241161) (lf 1080983770423492698) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 76974471659532) (lf 114912455614661) (lf 114912455614661)) (node (lf 111225898279995991730552880) (lf 909804095509250060) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 927837191354318991) (lf 810737553593761820) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015105872015) (lf 7896125277042280857616) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 909811792090505242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2105593) (lf 738671708252438548) (lf 2105593) (lf 2105593))) (node (node (lf 963870386419851410) (lf 981877088682983464) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282290327) (lf 7822239228152575868956) (lf 12282290327) (lf 12282290327)) (node (lf 14564384981) (lf 108862456250418) (lf 14564384981) (lf 14564384981)) (node (lf 3309861) (lf 1071941381091901466) (lf 3309861) (lf 3309861))) (node (node (lf 8117414157133615939732) (lf 1080971125167358006) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 7527055302971760164908) (lf 12819292319) (lf 12819292319)) (node (lf 761889) (lf 7305586267904576503816) (lf 761889) (lf 761889)) (node (lf 3440973) (lf 8781695105466144456742) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13624369291) (lf 878304191582781456) (lf 13624369291) (lf 13624369291)) (node (lf 97318121808009) (lf 6420151563962208682000) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486237360290627659) (lf 78068681285646) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1736884) (lf 6051207674188580175886) (lf 1736884) (lf 1736884))) (node (node (lf 114910844559497) (lf 1080971123422527516) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288702993) (lf 702645113075236888) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 1157536165915082788) (lf 14027448525) (lf 14027448525)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 981879287706239020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 6641584558137745408030) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955624935450) (lf 1157552660737228868) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3309867) (lf 891802890870800420) (lf 3309867) (lf 3309867))) (node (node (lf 122608365592731) (lf 954873085252239432) (lf 122608365592731) (lf 122608365592731)) (node (lf 2105535) (lf 1080963974449463350) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 7231871349203642138632) (lf 2105553) (lf 2105553)) (node (lf 3539291) (lf 1071967769371164714) (lf 3539291) (lf 3539291)))) (node (node (node (lf 112711552835723) (lf 734172511369134104) (lf 112711552835723) (lf 112711552835723)) (node (lf 163831125229611) (lf 7895909104260166680592) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912724082885) (lf 1071945231530573838) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039993) (lf 7305658328797149446158) (lf 2039993) (lf 2039993))) (node (node (lf 10182981059645553156100) (lf 878304192522305566) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3691421747) (lf 7895963151853741735960) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 891803996489564198) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440913) (lf 7305658333195195957270) (lf 3440913) (lf 3440913))) (node (node (lf 102814874558603) (lf 963877534318641198) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325083) (lf 7527055295275178770462) (lf 12819325083) (lf 12819325083)) (node (lf 8389369885) (lf 1157552661139882058) (lf 8389369885) (lf 8389369885)) (node (lf 3391803) (lf 909817290185850916) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 981896882039767116) (lf 1319057) (lf 1319057)) (node (lf 42336097181701) (lf 88519813185544) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789159081) (lf 7305793433487435923464) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342703) (lf 130849266352178) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 161631833489447) (lf 116561319788628) (lf 161631833489447) (lf 161631833489447)) (node (lf 113263121064130) (lf 725162012774154252) (lf 113263121064130) (lf 113263121064130)) (node (lf 1648386740299874350) (lf 675616913275142156) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 96216999387275) (lf 981891931351760920) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637770743847) (lf 7379472327789397770256) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104501263) (lf 909815645481811990) (lf 52232104501263) (lf 52232104501263)) (node (lf 2089199) (lf 891790797048430606) (lf 2089199) (lf 2089199))) (node (node (lf 10256777044239291973655) (lf 810740302842593320) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 31339772698647) (lf 6420241642551826022428) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 111061479538730) (lf 14430036119) (lf 14430036119)) (node (lf 3490077) (lf 8560199059796312801302) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 98966986260532) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 954849990743326750) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 7305550239107557474312) (lf 17114587355) (lf 17114587355)) (node (lf 3293511) (lf 882796791933206566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261177481) (lf 734173610343907344) (lf 110512261177481) (lf 110512261177481)) (node (lf 89462576903014139050622984) (lf 131952335093872) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035269) (lf 1071945231396356108) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194289) (lf 7305793435686459179020) (lf 16175194289) (lf 16175194289))) (node (node (lf 82208726765350394861289480) (lf 900827138327379996) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 855780697969049742) (lf 6420169582758764707864) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092016033906830) (lf 1071945232335880218) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3219847) (lf 81367216242708) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210772) (lf 1116985077504344104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 7600896313666168111132) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 141300800766002) (lf 14564368585) (lf 14564368585)) (node (lf 3227943) (lf 909811792627712026) (lf 3227943) (lf 3227943))) (node (node (lf 17044242358287) (lf 918841538850160698) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 819750798014988334) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 7305604282303086018568) (lf 1827037) (lf 1827037)) (node (lf 3457359) (lf 5503336490) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42333143965709) (lf 927831143100301328) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447385737) (lf 7600743184681767469072) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 1157532865903755278) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114521783) (lf 7305586271203111387150) (lf 17114521783) (lf 17114521783))) (node (node (lf 10134659219) (lf 1144003926019784732) (lf 10134659219) (lf 10134659219)) (node (lf 7583703057) (lf 6420178589958019465240) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 1071946878649925665) (lf 14027432137) (lf 14027432137)) (node (lf 3293449) (lf 1044916484390404116) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 107213927448620) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416524441) (lf 6420241643651337650206) (lf 12416524441) (lf 12416524441)) (node (lf 14698504347) (lf 1157536168196784198) (lf 14698504347) (lf 14698504347)) (node (lf 3522861) (lf 882795691481907236) (lf 3522861) (lf 3522861))) (node (node (lf 8191075032088930599054) (lf 1080973872671359048) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105533) (lf 9371873840927309676616) (lf 2105533) (lf 2105533)) (node (lf 1589410) (lf 8560036922513145774088) (lf 1589410) (lf 1589410)) (node (lf 3440993) (lf 909834881834975282) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552966797) (lf 756694357796782104) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 6198817656675055681552) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1157516373631746068) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016089) (lf 8781397854696597929998) (lf 16712016089) (lf 16712016089))) (node (node (lf 99516339658901) (lf 918841536971112478) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 6198817663272125448220) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 909818392851595302) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277077) (lf 8781397859094644441110) (lf 3277077) (lf 3277077))) (node (node (lf 120407194820755) (lf 1080971124630487086) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094124061) (lf 6862999530218191224862) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 130852689133650) (lf 14832804045) (lf 14832804045)) (node (lf 3375425) (lf 8781695104366632828964) (lf 3375425) (lf 3375425))) (node (node (lf 29140078370853) (lf 1144026468625399884) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065542299652) (lf 891801246032773128) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 131957033337000) (lf 891787498513547272) (lf 131957033337000) (lf 131957033337000)) (node (lf 3457393) (lf 8781541999571487998020) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 1335435) (lf 3375481) (lf 8560199086184591867974) (lf 1335435)) (node (lf 1315075283132653572) (lf 1080977171206242382) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 112163609419970) (lf 74775448403976) (lf 112163609419970) (lf 112163609419970)) (node (lf 1966252) (lf 1071931485487513608) (lf 1966252) (lf 1966252))) (node (node (lf 918828892453732493) (lf 810737553325326360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686285) (lf 7379409277394614468624) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 909808493555621908) (lf 114912724033677) (lf 114912724033677)) (node (lf 17047437498) (lf 78070828843022) (lf 17047437498) (lf 17047437498))) (node (node (lf 954848893111279762) (lf 963877533244899358) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11363464596172608667668) (lf 7526983236581629083676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14295802005) (lf 1157552658723962918) (lf 14295802005) (lf 14295802005)) (node (lf 3326231) (lf 1071939182068580374) (lf 3326231) (lf 3326231))) (node (node (lf 6862900449933387776138) (lf 819754099167117364) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094009373) (lf 819742001921966110) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 630578717978099720) (lf 6376087639) (lf 6376087639)) (node (lf 3522881) (lf 91264968376358) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134925950981) (lf 3359103) (lf 40134925950981) (lf 40134925950981)) (node (lf 100066833784994) (lf 1080981571400237142) (lf 100066833784994) (lf 100066833784994)) (node (lf 48933166964805) (lf 88520081621004) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654084813006) (lf 747674507313201164) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 96217938911371) (lf 734173611149213724) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 7379481334988652527632) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 738678859909857306) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718431) (lf 1044913185855520782) (lf 17114718431) (lf 17114718431))) (node (node (lf 118209782161559) (lf 918826693899681832) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 7379481341585722294300) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901719) (lf 17247649834) (lf 8120901719) (lf 8120901719)) (node (lf 3473695) (lf 747682206042079258) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730843) (lf 927848737836482614) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228243487) (lf 9150368779262130241576) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 666607514997129224) (lf 17114587343) (lf 17114587343)) (node (lf 3539273) (lf 8560181054193896308774) (lf 3539273) (lf 3539273)))) (node (node (node (lf 109962438312073) (lf 878296495001272336) (lf 109962438312073) (lf 109962438312073)) (node (lf 92919941079177) (lf 136352529088632) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 725164211931660302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445818464106941382832) (lf 909804096046317580) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316511015053) (lf 954852741669879836) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176664227982) (lf 7526974227183351070744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465169) (lf 90168610930724) (lf 5436465169) (lf 5436465169)) (node (lf 3318163) (lf 909808493555761172) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507029) (lf 819749701120606252) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120639541) (lf 7822338307344378200092) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 891820489163980868) (lf 16711884953) (lf 16711884953)) (node (lf 3408169) (lf 7231871364596804927524) (lf 3408169) (lf 3408169))) (node (node (lf 86441664369572614550798350) (lf 1080971125435793466) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466977) (lf 7600977388355065577518) (lf 466977) (lf 466977)) (node (lf 1810649) (lf 7231862342004387381256) (lf 1810649) (lf 1810649)) (node (lf 3391829) (lf 107757643005994) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9887797121270329483268) (lf 981891930814890000) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8560081976655523119240) (lf 6346382602065745772560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 981897982089117834) (lf 909815644944941070) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 6125057700878335901710) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 878296495940796446) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686313) (lf 7600770210677578252312) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 91262820859937) (lf 16174948497) (lf 16174948497)) (node (lf 3326221) (lf 738672805616582678) (lf 3326221) (lf 3326221))) (node (node (lf 1270064576834289691) (lf 900827139535339566) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 34638576115755) (lf 7600833264370896437278) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369947) (lf 1071965570347876385) (lf 8389369947) (lf 8389369947)) (node (lf 3309875) (lf 1071946878650040356) (lf 3309875) (lf 3309875))) (node (node (lf 270367) (lf 1144024267454660680) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 725156514947497992) (lf 2105521) (lf 2105521)) (node (lf 66527500509225) (lf 1044909887320309768) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178857) (lf 108857154650162) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 106663500726410) (lf 3473785) (lf 1044946171204354122) (lf 106663500726410)) (node (lf 810742502202319010) (lf 113262784905294) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 47834058006599) (lf 1157552656710696968) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 8781289767206029213708) (lf 1957999) (lf 1957999))) (node (node (lf 43433863553039) (lf 900809545872900120) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992653) (lf 7895918111459421437968) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 1157555956050935828) (lf 14832738445) (lf 14832738445)) (node (lf 208915800236092) (lf 78070828908558) (lf 208915800236092) (lf 208915800236092))) (node (node (lf 30238650343447) (lf 1116982328389730334) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 8855148809891132719132) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 10804936746) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522841) (lf 1044917583901769750) (lf 3522841) (lf 3522841))) (node (node (lf 8043618171440365453450) (lf 927840490224205876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 837756400431480862) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 8559919828922833928200) (lf 8523604055) (lf 8523604055)) (node (lf 3227973) (lf 891803990382493734) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 1144031964036055126) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 909815644810723340) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017433774) (lf 76971317215244) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 783713206245908618) (lf 878296495806578716) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 97318524477583) (lf 7527172381168909221904) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 882790193923629082) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056889) (lf 6125057704176870785044) (lf 1056889) (lf 1056889))) (node (node (lf 963857191877664914) (lf 954870334661230632) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015642742935) (lf 8855220867485170778140) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 107756703334433) (lf 8120901705) (lf 8120901705)) (node (lf 3195173) (lf 909811792090644506) (lf 3195173) (lf 3195173))) (node (node (lf 121508719730829) (lf 963877534855512118) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325087) (lf 8855364989270316662824) (lf 12819325087) (lf 12819325087)) (node (lf 778321) (lf 6124994647185017716744) (lf 778321) (lf 778321)) (node (lf 3260747) (lf 8781559997477323096102) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624254603) (lf 878300893047848976) (lf 13624254603) (lf 13624254603)) (node (lf 101716168335497) (lf 5829855753602429288464) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 1157516373229092878) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2031796) (lf 1071933684510769164) (lf 2031796) (lf 2031796))) (node (node (lf 114910844559503) (lf 981874339434151964) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288719377) (lf 8043483061248158040088) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1157533966891794468) (lf 7583965257) (lf 7583965257)) (node (lf 3449251) (lf 882786896328556564) (lf 3449251) (lf 3449251))) (node (node (lf 6789122479188201341064) (lf 954870334929666092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 1144000075715805212) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 107757643005985) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 8781397866791225835556) (lf 3195179) (lf 3195179))) (node (node (lf 122606218076311) (lf 927851485340483656) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564857) (lf 900819989354315830) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 8560027915313891016712) (lf 1777873) (lf 1777873)) (node (lf 3424599) (lf 1071965570347876394) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112709673787531) (lf 89619862355984) (lf 112709673787531) (lf 112709673787531)) (node (lf 32438747504683) (lf 7526974222785304559632) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 78073983287310) (lf 42336231399437) (lf 42336231399437)) (node (lf 13872528070709319761976) (lf 8781388847497343172622) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 46731190509573) (lf 878300893987373086) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686377) (lf 6346436649659320827928) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 882796797234806822) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 8560027923010472411158) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 927848737299611694) (lf 120407194837147) (lf 120407194837147)) (node (lf 11584834534455804051482) (lf 8855211861385427648542) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241820701) (lf 111061479604298) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 8781532974780047196196) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 954875284275494988) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 738678858701897736) (lf 1663171) (lf 1663171)) (node (lf 1621361843598065704) (lf 74772294025224) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244399) (lf 1044946171204288562) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 981901280086278228) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 666609712879534092) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826438094895) (lf 7231790286609372577804) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1216014783430656015) (lf 963859940656201752) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 26941189349391) (lf 6420223621556246741008) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197556295) (lf 882787994900373526) (lf 61028197556295) (lf 61028197556295)) (node (lf 2089087) (lf 882783597793673230) (lf 2089087) (lf 2089087))) (node (node (lf 1252030385236410391) (lf 774711505823563816) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 846777897163456660) (lf 6420223628153316507676) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384919) (lf 141300398063658) (lf 14564384919) (lf 14564384919)) (node (lf 3391773) (lf 891795195094941718) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 981883685752750132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 7600977379558972555294) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 639585916695986184) (lf 8523603999) (lf 8523603999)) (node (lf 3211591) (lf 1071947978161668134) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083657170948) (lf 878285499884830736) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 57727649128485) (lf 1117012565295038554) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 141296640081932) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577380161131920359472) (lf 76971317280780) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 927837191354310794) (lf 878300893853155356) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131404458746023) (lf 5829873772398985314328) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781587041621250719886) (lf 84667898535962) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2105585) (lf 747678905359712276) (lf 2105585) (lf 2105585))) (node (node (lf 1253401) (lf 981891932425502760) (lf 1253401) (lf 1253401)) (node (lf 855785096552431766) (lf 7896026204447548293148) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564384969) (lf 111055640870945) (lf 14564384969) (lf 14564384969)) (node (lf 3326245) (lf 882790194863439898) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615939724) (lf 100066497888310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 729121) (lf 7453160220494521352200) (lf 729121) (lf 729121)) (node (lf 3457357) (lf 107756703334442) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155085) (lf 900809545336029200) (lf 1155085) (lf 1155085)) (node (lf 128104984289445) (lf 6641512492847125954576) (lf 128104984289445) (lf 128104984289445)) (node (lf 181424653697099) (lf 88520215904270) (lf 181424653697099) (lf 181424653697099)) (node (lf 17114800343) (lf 6124994650483552600078) (lf 17114800343) (lf 17114800343))) (node (node (lf 7674638256168252850316) (lf 1116982328255512604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703085) (lf 9371648634557661675544) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 90165456699425) (lf 14027448521) (lf 14027448521)) (node (lf 3383707) (lf 8781541973183208931348) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1080958479508570156) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 6715371534432717832222) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 1157555959272161348) (lf 14832853147) (lf 14832853147)) (node (lf 3326251) (lf 909817289648717860) (lf 3326251) (lf 3326251))) (node (node (lf 105014031999119) (lf 963880282359513160) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 1144014369366966326) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 7305658325498614562824) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 127550328815658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293082253) (lf 878287699444989976) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 8043483056850111528976) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 1157555955648282638) (lf 14027432139) (lf 14027432139)) (node (lf 16712016089) (lf 7453232281387094294542) (lf 16712016089) (lf 16712016089))) (node (node (lf 86321931657363) (lf 900809546275553310) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 7527046284777389129752) (lf 3959857203) (lf 3959857203)) (node (lf 12544200349672429731860) (lf 1157533967026012198) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3457297) (lf 7453232285785140805654) (lf 3457297) (lf 3457297))) (node (node (lf 120407060603019) (lf 981880387217866798) (lf 120407060603019) (lf 120407060603019)) (node (lf 104466222637210) (lf 7600842271570151194654) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853205) (lf 1071967772794011722) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 8781559996377811468324) (lf 3506491) (lf 3506491))) (node (node (lf 1351843) (lf 1117004868713644108) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 88519813251080) (lf 46734143692805) (lf 46734143692805)) (node (lf 136904835670185) (lf 7453367386077380771848) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375473) (lf 1071984262045827122) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 161631833538599) (lf 1144030864524427348) (lf 161631833538599) (lf 161631833538599)) (node (lf 117661167575234) (lf 693631310643806220) (lf 117661167575234) (lf 117661167575234)) (node (lf 140203907735759) (lf 675616915422625804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113809185431691) (lf 1080953530968047640) (lf 113809185431691) (lf 113809185431691)) (node (lf 25841409253391) (lf 7527046280379342618640) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 82468875280406) (lf 61028197523471) (lf 61028197523471)) (node (lf 2089183) (lf 8560181040999756775438) (lf 2089183) (lf 2089183))) (node (node (lf 1252047979033116695) (lf 819747502097350696) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638307680295) (lf 7379472334386467536924) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962077846) (lf 141300800765994) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3522845) (lf 1044917583902031894) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 1144013272338382900) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341791) (lf 1144001175227432990) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 639585919380340744) (lf 14967070879) (lf 14967070879)) (node (lf 3342663) (lf 8560172046994641551398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261243017) (lf 878288798419763216) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 131954482577520) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 1157555955514064908) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145169) (lf 7453367388276404027404) (lf 16175145169) (lf 16175145169))) (node (node (lf 82209907429036952849072140) (lf 918823944650850332) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1071961176731410598) (lf 6641530511643681980440) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 747687708901818404) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 81369363726356) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107210760) (lf 92369916493864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7896044218846057807900) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 5503336481) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 1044919782925287450) (lf 3260711) (lf 3260711))) (node (node (lf 34636696870927) (lf 927843788759089210) (lf 34636696870927) (lf 34636696870927)) (node (lf 516129) (lf 7600959373956556062766) (lf 516129) (lf 516129)) (node (lf 1827033) (lf 8559982879317617229832) (lf 1827033) (lf 1827033)) (node (lf 3539279) (lf 127550328553514) (lf 3539279) (lf 3539279)))) (node (node (node (lf 42334217707533) (lf 927848735286345744) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104984289417) (lf 8043465042451602014224) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410282221707) (lf 891790796242821134) (lf 120410282221707) (lf 120410282221707)) (node (lf 17047683286) (lf 7453160223793056235534) (lf 17047683286) (lf 17047683286))) (node (node (lf 10403094675) (lf 1144021518205829148) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 1071946882073083940) (lf 16174948557) (lf 16174948557)) (node (lf 3326217) (lf 1071938082557280276) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 1144008874291871788) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 6641602572536254922782) (lf 16711622825) (lf 16711622825)) (node (lf 999920078253801626) (lf 108862456348742) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457327) (lf 891802890870865956) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627843104918) (lf 1080973874818842696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515697) (lf 954875279510765644) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 107757643006002) (lf 3473761) (lf 3473761)))) (node (node (node (lf 774704907479523466) (lf 774708756306296856) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068316686594672508940) (lf 6346391609265000529936) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738507) (lf 81367216168980) (lf 14832738507) (lf 14832738507)) (node (lf 16712016057) (lf 78068681359374) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525703317) (lf 927831144039825438) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661834789) (lf 6346391615862070296604) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368533) (lf 1157536166049300518) (lf 14564368533) (lf 14564368533)) (node (lf 3211543) (lf 82466727870486) (lf 3211543) (lf 3211543))) (node (node (lf 102815008776331) (lf 1116988376039227438) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107771) (lf 7600869293167915466782) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 1157555961688080488) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 91262820892710) (lf 3408193) (lf 3408193))) (node (node (lf 24741763391493) (lf 954876381639639118) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459212463588810756) (lf 1157533965012746248) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136355079848104) (lf 8560181037701221892104) (lf 136355079848104) (lf 136355079848104)) (node (lf 3482023) (lf 909834882371895364) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1597579) (lf 3408249) (lf 1044943972181098566) (lf 1597579)) (node (lf 1315079681179164676) (lf 1080977173353726030) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 116561655931074) (lf 1044909887320236040) (lf 116561655931074) (lf 116561655931074)) (node (lf 16107798700) (lf 8781695088973470040072) (lf 16107798700) (lf 16107798700))) (node (node (lf 1171471) (lf 819744752580083736) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 7526983229984559317008) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432077) (lf 909815645347594260) (lf 14027432077) (lf 14027432077)) (node (lf 1786042) (lf 882783596854001678) (lf 1786042) (lf 1786042))) (node (node (lf 954862087250813074) (lf 981874339568369694) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973625493) (lf 7600770212876601507868) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573102740) (lf 1071947981584711718) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3375385) (lf 882787994900512790) (lf 3375385) (lf 3375385))) (node (node (lf 8043492070650799079562) (lf 900818892459933748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8389107757) (lf 7379535385880762466334) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 7231754255613330292744) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 1044926379994726438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 100067236438178) (lf 1117010366271782998) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729259987013) (lf 88520081686540) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654084812974) (lf 747674509460684812) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 113810124955787) (lf 878288799225069596) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585063) (lf 7527055287578597376016) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717255) (lf 747686059164614682) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114718399) (lf 1071934784022396942) (lf 17114718399) (lf 17114718399))) (node (node (lf 100615985488019) (lf 927833893154439208) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 7527055294175667142684) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 141302814277674) (lf 5973401625) (lf 5973401625)) (node (lf 3490079) (lf 84665751126042) (lf 3490079) (lf 3490079))) (node (node (lf 103914386137229) (lf 954863187500105782) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 7896026211044618059816) (lf 8523341855) (lf 8523341855)) (node (lf 14966972575) (lf 7231790284410349322248) (lf 14966972575) (lf 14966972575)) (node (lf 3162443) (lf 8781541983078813581350) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900812294652559497) (lf 783715955024183312) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 128104447402149) (lf 139648916504700) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 738668406630522894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 679987) (lf 8560199054298754662412) (lf 679987) (lf 679987))) (node (node (lf 114908697059469) (lf 954870333855924252) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 7600761203478323494936) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 882795691481792545) (lf 5436448841) (lf 5436448841)) (node (lf 3326211) (lf 81369363791892) (lf 3326211) (lf 3326211))) (node (node (lf 119307280507017) (lf 837764099630121004) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 918820094212669468) (lf 3825541145) (lf 3825541145)) (node (lf 9150562459341049888920) (lf 1157533969039278148) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3424553) (lf 7453232293481722200100) (lf 3424553) (lf 3424553))) (node (node (lf 86441664369572614550765582) (lf 102265521143866) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 401441) (lf 9371900848231422787630) (lf 401441) (lf 401441)) (node (lf 1810641) (lf 7305649318299359805448) (lf 1810641) (lf 1810641)) (node (lf 3424597) (lf 1071964470836232234) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9887797121271134789636) (lf 1080953530431176720) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8560118005452542083208) (lf 6420169578360718196752) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 1157536164438687758) (lf 1679437) (lf 1679437)) (node (lf 1693423836756508760) (lf 738668407570071566) (lf 1693423836756508760) (lf 1693423836756508760))) (node (node (lf 46731190542357) (lf 783715955963707422) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 8043492068447412797464) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 91270270042150) (lf 50033618231379) (lf 50033618231379)) (node (lf 3211535) (lf 7305649325995941199894) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 918829992434565166) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 7822194193255813709854) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 1071965573770756166) (lf 6241869853) (lf 6241869853)) (node (lf 3375413) (lf 7453367401470543560740) (lf 3375413) (lf 3375413))) (node (node (lf 270365) (lf 1144024269602144328) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 725157614459142152) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 882780298319118344) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211625) (lf 1044943972181000242) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 872488965) (lf 3506553) (lf 1071967769371230282) (lf 872488965)) (node (lf 94569275629730) (lf 1144027565989544014) (lf 94569275629730) (lf 94569275629730)) (node (lf 1468220762757857351) (lf 1071945231127920648) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826572574799) (lf 6124985642184786214924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863667727) (lf 900827138058944536) (lf 43433863667727) (lf 43433863667727)) (node (lf 846773498580074636) (lf 8043492064049366286352) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8117504253868195217548) (lf 738672804677034006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1711438235534327868) (lf 1044913185855258638) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 47830836387863) (lf 89620801880094) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058213) (lf 9150296715071022415900) (lf 12685058213) (lf 12685058213)) (node (lf 12617996333166656897046) (lf 8657453098) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3244315) (lf 1071939182068645910) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 927848737702264884) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 7600959365160463040542) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 5534662808028219293704) (lf 6376054815) (lf 6376054815)) (node (lf 3293509) (lf 909818389160411174) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061028098951421956) (lf 3506559) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 22542605918217) (lf 1144031966183538774) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 1157536164304470028) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1974385) (lf 882782497342373900) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764490) (lf 783715955829489692) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 131403519221927) (lf 7600959357463881646096) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491791) (lf 891797393312587802) (lf 131406606491791) (lf 131406606491791)) (node (lf 1056881) (lf 738671705568083988) (lf 1056881) (lf 1056881))) (node (node (lf 963870386017198226) (lf 963862690173468712) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292327) (lf 783712105391308828) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 107762944606258) (lf 5973286937) (lf 5973286937)) (node (lf 3227941) (lf 84667898675226) (lf 3227941) (lf 3227941))) (node (node (lf 6936696433977169445004) (lf 981884785264377910) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325179) (lf 9150512894450206359592) (lf 17114325179) (lf 17114325179)) (node (lf 778273) (lf 675614714251886600) (lf 778273) (lf 778273)) (node (lf 3293515) (lf 1044926379995054118) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10403045515) (lf 819744752043212816) (lf 10403045515) (lf 10403045515)) (node (lf 128105521160359) (lf 6198790635077291409424) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 88520215838734) (lf 1663051) (lf 1663051)) (node (lf 16644735156) (lf 7305577264003856629774) (lf 16644735156) (lf 16644735156))) (node (node (lf 97316510998665) (lf 981891931620196380) (lf 97316510998665) (lf 97316510998665)) (node (lf 7583703087) (lf 8855139800492854706200) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 909817289648668705) (lf 5436416017) (lf 5436416017)) (node (lf 3482023) (lf 7453376399873705295892) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576596) (lf 963864889196724268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 6346436652957855711262) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 107762944720964) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 90163309264932) (lf 3244331) (lf 3244331))) (node (node (lf 105014032031887) (lf 927851487487967304) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 927841587118587958) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 8781388844198808289288) (lf 2105561) (lf 2105561)) (node (lf 3359067) (lf 111056177938474) (lf 3359067) (lf 3359067)))) (node (node (node (lf 95118293049483) (lf 107212048400400) (lf 95118293049483) (lf 95118293049483)) (node (lf 163830319906859) (lf 7600761199080276983824) (lf 163830319906859) (lf 163830319906859)) (node (lf 12249052440094493458444) (lf 1044923633766301710) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2040041) (lf 747675606824828942) (lf 2040041) (lf 2040041))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686353) (lf 6420223625954293252120) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 1157532867514368038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3375377) (lf 8781388851895389683734) (lf 3375377) (lf 3375377))) (node (node (lf 102814874558611) (lf 954870335063883822) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455803985946) (lf 6715398556030482104350) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8389369933) (lf 141300800831562) (lf 8389369933) (lf 8389369933)) (node (lf 3424567) (lf 891802891676336164) (lf 3424567) (lf 3424567))) (node (node (lf 1319069) (lf 963882483530252364) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 747672307484598280) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 1044909887320375304) (lf 136905372803273) (lf 136905372803273)) (node (lf 3285391) (lf 1071967769371164722) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 1080980471888609364) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 725160913262510092) (lf 118211393167559) (lf 118211393167559)) (node (lf 1648379043718479918) (lf 7453151215494289850380) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1216014783430770703) (lf 963877532842246168) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 26941189316623) (lf 8043537100045640073232) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 891795194289332246) (lf 43435743043599) (lf 43435743043599)) (node (lf 1720445434923302974) (lf 8560172033800502018062) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1252047977422454807) (lf 783718705078321192) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1499191) (lf 7600815248872875294748) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 108862456250410) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440925) (lf 8560181045397803286550) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280076) (lf 1080962877555081268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 7896134291938117009438) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 639585917232857096) (lf 14967070935) (lf 14967070935)) (node (lf 3227975) (lf 7305793449980110340134) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 734172510832263184) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 119857707188314) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 1044923633632083980) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194345) (lf 1044912086343630860) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 819744752848519196) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 6198808653873847435288) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 88521021472794) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 1080956280485314600) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 819740902410338332) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 111061479538738) (lf 16711885015) (lf 16711885015)) (node (lf 3162407) (lf 891797394118197274) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615890572) (lf 900822190994817082) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819226783) (lf 7600977387255553949740) (lf 12819226783) (lf 12819226783)) (node (lf 663585) (lf 8559964864919107715080) (lf 663585) (lf 663585)) (node (lf 3490125) (lf 108856349179946) (lf 3490125) (lf 3490125)))) (node (node (node (lf 15944059559941) (lf 900827137522073616) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716168319113) (lf 6862873421732043227152) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459003467) (lf 882783596853862414) (lf 181425459003467) (lf 181425459003467)) (node (lf 17114800311) (lf 675618012249899022) (lf 17114800311) (lf 17114800311))) (node (node (lf 7674638256168252850312) (lf 89620667662364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3288670225) (lf 6198817661073102192664) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 90170758676516) (lf 16174948559) (lf 16174948559)) (node (lf 3178761) (lf 909808494092828692) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 1116987276527599660) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 14967070923) (lf 909835981346619425) (lf 14967070923) (lf 14967070923)) (node (lf 3391789) (lf 90165456748580) (lf 3391789) (lf 3391789))) (node (node (lf 122608365592719) (lf 963880284506996808) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548465) (lf 8855365006862502707272) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 7453232278088559411208) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375457) (lf 130849266352170) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112710479126669) (lf 734173610880778264) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 8855139796094808195088) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 725164212334313492) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016057) (lf 747675608972312590) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108257235091) (lf 900827138461597726) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 7600842268271616311320) (lf 3959873587) (lf 3959873587)) (node (lf 12544200349672429617172) (lf 909818389160312865) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3490065) (lf 747680007018823702) (lf 3490065) (lf 3490065))) (node (node (lf 120409073885339) (lf 981891932828155950) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 1157555959674814538) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 1044925280483426340) (lf 3522875) (lf 3522875))) (node (node (lf 1368227) (lf 112161125793868) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 882794046778015752) (lf 46734412128261) (lf 46734412128261)) (node (lf 136355549880520) (lf 882780299258789896) (lf 136355549880520) (lf 136355549880520)) (node (lf 3408241) (lf 7453376426261984362564) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 1144030866671910996) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228418) (lf 725164211797442572) (lf 117661570228418) (lf 117661570228418)) (node (lf 140203907735727) (lf 738667307521572876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938927759) (lf 1116982327987077144) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810471) (lf 7600833256674315042832) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 88520753037334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2089151) (lf 8781541969884674048014) (lf 2089151) (lf 2089151))) (node (node (lf 100615582834835) (lf 837761900606865448) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 7600833263271384809500) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 5503270945) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 738675004639838234) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230805) (lf 900819991971561526) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228309039) (lf 7379481348182792060968) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 8559928836122088685576) (lf 14967038159) (lf 14967038159)) (node (lf 3408201) (lf 8781532975879558823974) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92369178460297) (lf 756694357259911184) (lf 92369178460297) (lf 92369178460297)) (node (lf 89464347826477860678565896) (lf 1144046257687216240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 675618011645919246) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145137) (lf 882782498282045452) (lf 16175145137) (lf 16175145137))) (node (node (lf 82209907429036952849072136) (lf 918841536836894748) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1071953480082833550) (lf 6715317487938654404632) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465229) (lf 90170758348836) (lf 5436465229) (lf 5436465229)) (node (lf 3252619) (lf 1044916484390076436) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252200188107194376) (lf 107213659013160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 8855274910680699322396) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 127554154201138) (lf 14564368537) (lf 14564368537)) (node (lf 3309863) (lf 1071941381092163610) (lf 3309863) (lf 3309863))) (node (node (lf 86440483642843358226989070) (lf 963872585778118714) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 499769) (lf 8855337970971087274030) (lf 499769) (lf 499769)) (node (lf 1827025) (lf 6125057697579801018376) (lf 1827025) (lf 1827025)) (node (lf 3195219) (lf 130849266090026) (lf 3195219) (lf 3195219)))) (node (node (node (lf 42333143932933) (lf 954870333050617872) (lf 42333143932933) (lf 42333143932933)) (node (lf 128105521160329) (lf 684626316519211024) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043708269824413548682) (lf 891801246435426318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17047683254) (lf 8559964868217642598414) (lf 17047683254) (lf 17047683254))) (node (node (lf 10403111059) (lf 756694358199435294) (lf 10403111059) (lf 10403111059)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 1157555957124677668) (lf 14027432081) (lf 14027432081)) (node (lf 3178765) (lf 8781695095570539806740) (lf 3178765) (lf 3178765))) (node (node (lf 1270046982769180699) (lf 810743601377476654) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 1044943972181000225) (lf 1810525) (lf 1810525)) (node (lf 3522863) (lf 909817289648783396) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140627843104910) (lf 1117002669690388552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 9150666037728258162766) (lf 1515681) (lf 1515681)) (node (lf 66528037642313) (lf 74770146476040) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 1044942872669356082) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918820095555379338) (lf 878296495538143256) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11068316686594672459788) (lf 6420178585559972954128) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849485) (lf 88520618557460) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114554555) (lf 882783596853936142) (lf 17114554555) (lf 17114554555))) (node (node (lf 117110136316053) (lf 954852741804097566) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 6420178592157042720796) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804037) (lf 91270270304294) (lf 14832804037) (lf 14832804037)) (node (lf 3227927) (lf 882787994900447254) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820747) (lf 95668451377198) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074925) (lf 7379517371482252951582) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (node (lf 3440961) (lf 882796790993469478) (lf 3440961) (lf 3440961))) (node (node (lf 29139809902597) (lf 954876383787122766) (lf 29139809902597) (lf 29139809902597)) (node (lf 1459212463857246212) (lf 909815644542287880) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1117024664621220008) (lf 909801897023062024) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506545) (lf 1044942872669470788) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p30304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c4021447187e2131c238516b83ca12fc04791078b72441c0e347d383ce0dec0ad81948e53070c2a887d30e5145a6293810f0275459e0f3838500b20662349c6ab0ad61a4a22fc04d08bd459629c814ea2c700dc05647418e82086a606cc0d07f94586147915f891e182a23dc47b22bb013403f46f98df21e963c387a4a2b71ffc37bc7e10ded456616d84d1017919b60f4834b0a6204ec80d866c8d1f15cc1c4868ea2af208438dc7e10e35455641181c50da71b4c39451538bc20d2484dd09b0c69454621b80408d1f1a3c0ca514f851e1812890c04f2241290635886b5147e29042ed514d81be43b2384c80b0e11452e06e800ca2931dfc1e4514783d204fc06091458e12202c3795143854634223b6c8270ed91c5638a8196a037203c385c7e10e153416167863499df33bc6a98427203634126a9ccf51a320a7c6b44cef9a2a355414f8cee97f30144006478f8f1e2fe46a3842b1aa5450635a8604a20f1c7c3eb46f5818612ca367c6cf0de91f4e36987d28feb1fd438fc8270e3d1f1688387c68d971b2c3e284f688130fa4204513f848a084289ec14101b604ba89ac5f704c51e3e5fc842d22691b1688e84f107fa1e3c36287332277444c103510da21a0ff2108c1f5042144e6080864aa26f16e433690d70fb544d62148d62a2671ad435985d30b9e11142fb51318d6a1acc2fc512f87c20f6c2828314a25b10f4202512b87fe44a6886820690131ad435982510bf11b361e4877f0d9a202433451278d6a1acc12385f8a24b0fec606d10d04092ff608083148ff71b3c3fd4bf997fa2fe42138c0ca2471e8440587f88e931b4c3a4512181be003288fc05300194476359864aa237104c88cc3fd222f1e243c940ff81fe193288ac2db09a218d240cc81b1031444e17d864ca2231e4439a8208a21f420410d510d8e66442e3ea878ea2131004221510790162072882c20b04c541ce027818e8f8300043e087ef0d812a76236827b01722a7236bc8130dad1d063a090730825440e35885a50bad44062bc8175036943fe1d6817d03bd089e86f8226a1fb0b941058260a1f70f2433590d70efd107e1f5841ea1df136c877416f82e605bc00647df8b721f7c27b50f98b721a6486887d681f30e4c0f780f902e206ca0c5c1ef0af2062a87bc3b105be087c15d4825904a209c40b50f583de0e3c1d483e6a1b30ec486c501987ba0f3480c50f3811a022c56d50f187160dd2877c401088943b6025800c831716642eb41898316000c0c450eb8b82170c1f350e9880215ec24750e78aea15dc20450e588b612ca871cae501122bda3bec77d07911d563aa90730821438614e8218971f2e3c046808b16e12e3e5c780891779089e1138260880f0fa420350d3a1a60f2286fc1f503ee098286ec1f7044d436e025807ca1b3087c19a50d78d9a202238ac5b90e2a206c3ec475790361d5a180c399060143560f7857f00f606d23efc7d910361f12368c6d10fbe16e236ac5b90fae1b5441286968eb30e1c3ac47b78b7a12ca3acc56f04fe11c43ac87e10f6d434e3bd90d1904e20923b4c45b0ab91bf640a86fc86030de419c82f107921da418050cf87921da63b4881b0ef91c3e401870ea19b1a7c32f50cb8a0a0412347c71b0da2208434750c985ca0e44105828e8ed7202c3b550c787220b941f3414d83e205320ecc1ed03b131ee24b841098f331e463d83e6a18b16742ae50c383da07c456b50c19a2234341f350bf8d46189a670cce119c60f9a85ec3a906e942ee1f685daa1730fac00650b787d2003285ac1f5060e090c10850ad820642b408450b386b642b2858c7a908b142be2338456a15b14fc0a850ab88ce1152854c455209209c20a8c1f102a1429e24b8ff88dcf1b9c40a87a8a14b025c8508796a1471ce43d450a190061ba235dc4110f2a1aec3d48454a13f1a6c3314771904e1dc220cc3eb08311a663548698a13b1abc319909b87921fec3fe8780a13316e43e788270fad1f2e41387caa12f1fd43dcc8270f7142568248456a1270a74848d051211f1d34137508d8626084a2d8c7690ed61b2c366877d0e2e0f242d88198a1171cf4380c7ef0e01314614f82a918a1422683684108f371f543cd5087a0b21162842d07f04e51af635e8000a1070a7413950818e561cda364c6c90ea941fe3a9907d80021b0e36286c2a0f7116483cd04904e541de22c9041082141d63a0841520e71b243ce5071902a1b9a837c6b50d6617dc2fc84210452104410c906d8f361f5439f47ab90061eaa835c021041141a600c82088e9f008435fc74f040a1afc39747358d921cd2833c72b0e9540d60009035041141963f787c0a0c70a7c13750618552087282fc42708211d8639c87608e57204c395505d81f2003236fc8130dbd1d8e3f78762a0b7115c82cc0010f56415e40186bca0ab030c829c0490161414639c8218a09f0084102504d8f5e1162825d03d07f541263a987af8faa1eba823c495208b1164821c415208340a43d4503f88ae0ffc81ec7a70f13204c3c4503b84ea09ba81cc207206f000481ac72b10261ada819c049001940c610e902fa04209ca816c6b30c9940ae3a98272a05320543ca502790061d3a812c29f203a408e10e90218e9a1ce640a8738a03f125420a501d853e09ca80dcd27053e35f280cc1f70575405e26682d90bc618ca80ac4170885) (ReplayFast.packedGroup 6 0x46d2908c4e10a76110a907c2311b193ade00e8eb6a41b3e6c14e8e94a347012c06e819b1a0a061c082810906e20dcc0f691a2a41747841fd520983420612903c0110d8148161728080a4070abc125c24b044548060c381ef0346175a376c6ed0ea547fe21e84068dcb0fec03286e50f2147f68258454a3f71b2413744338866106a8fcc435083546be11791aea3ef0a8c13751f5892a103a8f9c01320f947c639383c8a3df0a7410e5023a04609ba8f6c435083947ae20384050a6615ec2eb51e98ee61df28f3d06704dd479640c87f6a3c70504022503da07a11528f0c7890001477e813826ea3bb152422b51db853a09ba8ecc42b082544fe189913ea3af08a410751d5845208926ddc42d1b75474e8e28686a087125c8218454a3a344fc122830f044608941d883e6823304dc0088119239f1c0436051cd80221b1a8e5c1c9015947161b891c4a3930c241218210a38f137c06b51c586e60f9a8e1c545020d47061868212a37f0d8413851bd855e46ee1208222a37302e403251b78852104a8dad14b083546ce1148204a36308e48d7c013040946b615b8222a34f437411282910452469a8d5c29104dd46a6248841aa34f1afc13751a5852218bc31446e18172003c35e86e100c9468e1ab83e6a34309bc114919f8522088a8c4c04b216d46061f485daa2e30fac863516b874a45aa8b4c1410209454e155875d0d6d452e2488454a2571154879c42121c7119c20250d98d7240a420950c783ea176a682c04b01ba066c0c648278c5a15248c4481b892e105240ac63110271fec3ec480b8a0a10223d2c52f0f491ca60f2872890070b648a947fd899e46023f7c34f21b116c60f385b08fcf1834895468f83ce1a3a3f2d0f321c519b6356866c8fc707a48b444718ad211c23f0c6ab22e11f563578d048f47012c8a5478786aa431a335c6ad0cd5199e3568666832f079c0cb419583ce06520ccc1e703311a5e3548696817707ac05d46698d5a19a2346c6ab0d1903060f580c0817b07ac05e46358d5e18d209fc1e9027d04ee0f4813a827b07a409e468b8d561a2a348c6ab0d2118c635786308eef1e1c3bb475f8f0e1d7a3adc7870eb51c763c3871c8ef31f843d147278fc21c9a363c7790d8d1c163bc87048dcb1de437246dd8ef21b72381c7d50e051b8e3ea86e28db71f5436d47bb8ffa1eea3dac7fd0f691d763fe875c8f9b202c3e647c790161f1a3d0c80b0f411dbe405876e8fa3206c3e8477390361dca3e7c8270f9d1c463f787108df71fbc37d46e190061b823eec8150fcd1b6640a86d88fb7204c3f245b98fc616e23ecc7dd0b711f5e3ed85b88f071f642dc47818fae16e21e4c78307911ade3c083c880031adc00046c78d8e000235cc6b9000146761f49032838307940e041c383ca070a0e2c1e5038906fe0f281be817f07ac05f41c783ca071a8bfc4cd22fd43962cc90e4a2fb07cc8be517583e645d222fc3ed08bd1a4e1c18692a2b307ac8ac47d38ace1f4a88ac6af2229439e1f490e6a1df14ec877510183de440287fc1ed21fd43f61aa90fca1d3136c87440d983e6036206bc1f301ad06ce0f781b2880b0fa420240d583e603520d8c1ef036106be0f781ae836b07bc0da446187da11820f0c1ed03c107760f681dc8c8b1ad432250178d5e405a201c3e9080510761f5841c88370fac20d446587da11920a9c1f102a5053e0f8814e844707dc111446387da118a112c1f7044908860fb8220841f07d4107420d83ea0832109c1f50425076e0f681da83bf07b40ef444983e61122896c3e9225945960f8916481f315e407c50d5872a43523bfc23d07921dfc3a3c80b0e8d1dee3bd83c88f0b0f243c38784a33707240575197895a107a8cac049018602028c5c0df039241ca25dc04f231512d615482a31f010b1625d85bf09690afe15f83cf058944ce2788d14901320248995143a0521cb2895cba3092a319a360c6c10001080e11882029a4f44642084d1580420ff25efc6b10d052f6618b8509230d1bb63ea86ec97af00848954bc19a32349c2138d14974b1ad45d28bc10bca17845eb4bc18d6a1acc5ef85e317b12eae01083fe973f1acc5cf4ba58d6a1acc5d54ba3a32e46546b44b9f97462f045d285df173d338e671829d055234aa671d14319c54666814874ca32f126424e8d5aa32b125c6bb47ed882a185c3f68796977b1ad43588bbca113422410e518da31a1e5a3f6c8030fd9464e39c878a97471ad43598ba2a3230874361c0010d861cfa8c7c0190409463640187ed0c352f262858bac978317842f18bc097472f245d185e5177d2ebe06f81c902652eb620a879580021e5440a86b897572eb45d785df1755462e0e480b48fd720543f55189892211628c3d075043946162848414a307109c1fd5095a12a09ca5edd09504e1290630a861314812a9e5538ab1011e2a1a5decbbd17b618445eb4aaf971e2aba82bc1bb0dd3025c00090570dd11e9609f842f0e1b1e94386518180520b4c02c9146a2ff1abc16c85e30c6906de2e885c5072606da8bec2e701a945ee30b84550f5e1fc28bcc149020d112627282ef01ad111e22385cd0891439626990e4a2ef136c2bb85d68c671abc319517589c603528b9c1ef036d45c61c48690a2ab1594355858903ca0df40ae839d22aa1a428b2c12506a245928b7c5350b3e13542eb516d8bde)) (q (ReplayFast.packedGroup 6 0x424082835702a143d631b860688ff013423f8460a1df093c84ac32904490f4e1e99230a0f30f4c917506f87a6468a829c3d323a141361e991d2a05b0f4c8f54d7d87a648026bbc3d3238935ce1e991769adf0f4c8b7418b87a6062a3c3c3d30f0d35a61e990f48baf0f4c2eb43e787a60f9a6b1c1471a21356e010912907f9355619982248dab146c20f43a78b2a0e9c36a4d538e0204526a3cb0b021a2b2a55fcb01021e2afa69dc08b0112174a695c68103021a0a688c0c3008106661c485731a220662692c6cf0e3134761c485731a33065c688c71b10421a42406c34b0a6219ac31987fb1019342624a86ba99fb142418b874099eb08a410c4ce38842104266fc505080d334e8d78013206d3336027919a8df31be42174c8d84a20af263ac02107f531c6025819b0105319e233808298a340a42084c4d833603740844c3d83761bb613986ed012d300624b86ba97bf13c45e1c01f177f47841fe4ba58a12104a5d1c51b083929061d386968e2b0e2402d87149307079c1c280630e291f9e1f585da8e9f41e422a47258d9e1c92362c23104311ad61b0907a8d67091410746b1804244921e9d25307a60a4435a860308ce1b14358854917be0d843598647212a34ea359d2530d6635ba358c6b10d011b1669286471a211ace1e982910d6a1ac48a086030d0209d423385491a4a47ec22b45d3a3f611522e7d11107f51726114904e8b8308c410d43d387a6173c1f5925087b70aa410c43d38d621a0c34085c90b8215740c083db0d8a2efc02587e70d66173c1f592490d6a174c3a786030c0a01e405684b707a625ac404c9830c1e25e23f3c5cf0f1f0fac5e0474f830643b2362d1710b9d1ace1ed85cf07d649243588d2b1aaa1a0c1b086b3218e337a359c6b3228209d43a782708d6749241148ba50d650f9640c878287c341343a943db8b9e0fac63843d387ca0f841ed83d318a21f9c67046b3a26235f22e7d2530d8a1acc2e78c8d23011b76361821a8d671b7492492530d8a35a43c78d09101231d435986b50bf217dc2e985c109624154600480997462f0a3c7c6b50d8a0f941ed91271012453a36ec6c50d6a1acc2fb925307ca0f6c3c785cf087a1b74893828f0c1643bc88e46dd8d8a1ad435985f70dba17e41148421148230f435a84110f2e1eac5cf8454987b492436286b50d6617e411486dd0f1e494c2e78a411aa630f2520c6b51482125468c8cf504321cec813826f185f09d43024bc399c641ba3f3c2a3053e31322e7c6b30d6a17e42fb85d30b9e111412d8bbe8f1f1acc35a86c50bf208a42fb92530ba649242e084b11012300412d9055087a1e3c62882190fce1cdc6a38ccd0e5600845e1478f8d8a1ad435985f70bf2202460085d32492170492984b120aa1b741f283e107b60f4c6708c4d05461e3a600c6b50ba6173c1f283e1088a0984245828b0c15202636291271012122c204912f20591b7635986b50d8a17e411485f70842174c92485c124a612c41f283db1ab634746178cd322820a3c67e8a410546319c82a9053180202dc009803308221b743ce4cfd87b6494c3628c2f07ca45041478d5b0d6a174c92485c109621f9c67e88090916180a3f3c6b30d6a17e41f283e1042a41bc13090550fcd30be68e86b30d6a17e411485f70ba6173c893825b19fa3004222829f04321cfc39d90272076182c2458c2f001e41f26a5c33321b933be3fd882c991b1ad41f283db03ea453a362c6c507d231c635a83e507b6180c302848b249d316e1228222987b174c92485c124a612c44b59180978307dc2ed4bbda04e09ca3c7c6b50c061814233827518b609ba362c5d32492170492984b10b9e110c3628bbd0f1e35cc6ad84271a951e3e35a878f173f119c301478f8b9e174c22192490b82494c25886c5177a2f043c786b1187a41545cf8c5b18c309cc1b0868298b71ac43a987af24a92e7e2e785d3088649242e0925309621b145de8bc10b920a8c5cf8c5b084e31c261ec5d324a61ad42e4848f0c052e7e2e785d3088649242e0925309621b146b18b9f177a2f043c782a319de31841229055177d1b1692992491aaa35dc6b48d7d084e1b1466f81f52276495c1fd801b003e30f4646828b2119495e358878d0f56495622b91618a921a0289dc6b508ce11b4305828b18791b169248d551ad2109c3598021174a1b125e1c6b322752efe35a85d30b920f941ed9160974b08c411482231a112e7e5cf8a4117492ef635a86b1177a29045df860f1785494e1f6925187b61ad430283e50c061204927d0c7051d493621383fb2497445c20852498d6a1ac4313524785c2453406a5245836206d41c98106a48715f41c781b4a4830edc0ef523f807a0d6c0a94c5b98b2316c2eb523d8f2a104291dc4210bf548e624a8454a46f1694258507fa0fe09c291ac3ad06e9475e13a91d6a4671b043888160a4630e4416e83e6986b30d461883e6997332e465b83e6a12f127c84b8632a17f0ad485f522f9d0e34bc15c83e6a45b41fc137522b9d0e10a46cb522984520c5c10d5227885236f2912c2470445488e3d58456a37f09d48df522185de02c212cc259243f0c2410851fba3f61ec290ec29104e5486e35e920b0f5646d290cd037040944ae24b912aa42f1cbc8138270a25744ac2085215803e3ac2857c549215d1ca62c48728a42747841ff51b58842) (ReplayFast.packedGroup 6 0x5340a7854300854e762998506a73716ec2e2851ca73301f4040857f036543ae1f390eb0ba214729cbc48d0bad4e560cd8104a7270ba41778080a38f01f48e38082a723182c2248080a71f109c86c538d83de07cc03e5365884e4d92110c2af04414dfe1c9839126fe0f5c1c9839101ae01f207cc0f901054e2e24380d101014e26213923ca70f10a49055385865e0ad486e5383887e010a9c0c3b90cbd4dfe04184df00f94df61d483e6a6f30ea49bc537b871e06ca930c32724c208929bcc3ab21b94dde34d8680a6eb0934112537386a2053a9b8c07f072a02029b7c3b703c14db60f881ef02054dae3c883fea6d306841f35367851a0a141f353658852367a9b1c53900894d8634d865ea6bf153c22b535d84a20112977c4a708ca4bbc230535b853e1b129acc5750af6118a9abc42708254d5609a8034a6a719948e253518872107282dc54f20b5464e8c983fca69f0c5c330534d862e427a9a5c46717554d26148862ca68f119c9a2c4212415204e3578812a13707ac84d481583d6205287dc1e921f50e9e0f283a6930715c44c14d7d809635f23d2c1e90f49200e3568802a26f07a489b52f389824bca075c02101d51df61bc877ca45f07d491747fd8a5e1ff299bc4d3266d4c7e16d931e9d470b3c751528780324a1a953c34f254d46e606d800ca29f003c8dc468f870e453a133c6ab0d1d03de29f80f684cb099c1ee8264a2830d448a047e18ae61f8297ac3b325e912a602884a8a53f169494f529787764a5a894c35f225148fe2a1923ea11b07d48465343802a10b41fe5341801a010406e80df267f0d6c0a7533d89b2035299dc6370bf14ce62138c74a66f13542025335879e0f7419a531f89a202f48ad931ea66714b42ef866aa6630b7415d532f8516083a751c6130c653a7674e8ea9092a3a8a996c3dd07ae0c52239c473080a1354230532b90324c8a994c01b24254c9e40c868ca64b087c15e509b85b6134484d53238aca1a2a409c4d1102644523bbc77710454c8631b8626a63707cc0f6931aa63f0b6c318531da2ae065a98dc007015d205616d84d110294c66026848108c54c5e34d86889a4b349406053158aca154a989c25b041d416682c8454a62319bc2fb530f8cde17e2986c29d0ba54c2e24c82a30ba543ee1a5853121f54c2614880aca60f0d2c298866aa60b1e1440886698a6219a2981c1f303e20102980c76d0645143e3eb87cd0a1d44de356834b0a6244da97fc6cf0d6d03de07b814ea5fb1e7420852fb8aee1a1a8b7c57922dd4a1e13d82049a034bac9434b0383ce07ac0f28a6100722c0a603c5970a392fbe6808c0704622fba680c22f0472340297cc2a30c2d4bde2bc81b4a5eb04a42d181dca5e7148c2c585b889ff0b9c06c44f989f213fc2eb52f188f2118a977c41f24b6106a976c33324dd1b9e24c82a90dcd4bae20e84d5083d4ba61c88314a5cf06ec08a52e588c6134c23252e389ae1912970c4370839498e00a9262821313c408452df8c960d6432947318df61cc296ec6471a194b6e3238d36a5b307cc0f7807ea5af191c69952d583da07c428d812ca5a71a6c3124b9783da07c45728111172d4b4621082290bf94b3e0f981ed015d12a60f981ed095202ba966c421008142068408204a59708bc35852c98cde1932963c31f19e54b1668b842917e51c4e0ca81c30e3e1c4a2e7c0210b9d45263849148a587119c90552c1866604aa075c7890e560ff40758206a57f07cc0f88229004e011c5f252bd8cde17f295dc08918254ae636c86b897f710b42138bfaa56f0d4411240a389b2028a95ac355069a0892959c28b04254ac62ba85970ab94abe02781c92316037c956c1850af245ca955c43908354aa624b8bac8dcb11b437252a7869a0842952c00705d60b7c05852a385be0b8c2fc52a185b61344319529f87d60fb430e84d7096145161a58531027a451405f529d87d20fac2e285c708854a6e1f583ed09aa12ca94cc3e907d616fc2de84428cd30d2c33452978b52078294ac53b0a661072949c28905060f9a948c281050e0f9a3a2c8190e894a3e938864509ca010a946c4ab08c14a2e19690dca51308941d8834d07a54a1e226841ca5034a04942d285093212747f152859fde125c7f45283877616a40ef52819d223a2424a8e8a81470b8405180d4a4b7165c92d527f88da0fea93ec5a3248149ee2369279a07a0ffa93bc57f22e549d61098355041d49ce12b8210a4e31384322526f856e4372936cfe708523f7a935c20f07220842934c51b025d499e123820ea4cb134c25b526388520fea930c35b025547ae8f585eca4bf109c1fe525d84a2088a92dc5351ae5496624c8458a4af15dc2475255876604a42d181e08dcf11643738096a4a7169c2d4862ca4a3091c2fe5249882e12ca918c1f303e248c25f4c19317d148c6122803ea45f4234283520183e607c401f51fb89ae18841718644a3d71e6c3f451d38c1218148e8c4dd0c891c1608e84150e0a1e728e2c69b0cb9468e1d6859d03020772606c02118191b7618f86dca2ef0124061919500fe45be1ca81b28efb0e6419c877ca29f15cc0318d18a28304840a7513b868a19a216ac2d50c6144c62a2835f02a52a6e898805b00c62a6a898cb1d00ba29aa897c5350a8604ba894c545029d449e0d38102a24b18dc314511d810601fc17380d6a223))) (q (q (ReplayFast.packedGroup 6 0x545601f834f29f1544e1a69272aa23153c0b0550f84460cd2a86d4c70669538e27294e2aa1707ac0f2857f0af22a1c547950987e2139c6a65507823e0032a82c11f273d540e129820eaa030f2c19a54ff824e0032a7cc39507ce0b94a7c54fd82d653ee1c790bca9f30b9c01f4d1f9a16347a8e7d1cf292953de01086b89a17191c68554f5872645caa79c021271153c600b86b8a6fb0d349be54ef853e08628ddc2ad23751b6e34386830b3615d42ae42b5856a4a2a01ac6db221600d41fe813509e2041aa76c103020e15f40da52658b324992a75c35702555036056940d016153a62728644a9cf15fc0da54e581f606caa71c2ef01a903ae00f86d7045e03ac01a54e187620b8c1f352518cf64942a6fc137002203c2633cc67207d53762ba853329b7165c2eb51c3a3861942a6cc46d08ad535e27086028b0306a42c04bfd8c9a192c3308393069a2ff21a9c34d06a61932a6ac1f729a73df43238f84a9a3066c0c354cf830a16740c654cd8c8e3df2a65cfc705523dfaa64c29d05463ec2a63c1f70019531614e82a91f7d530e13d93e4a983169c25c54bf8372025a8b5c3130421164e2c9916aa77f007c9df481383d6204a40ac6af1029426e357909a8dcb006c37243a78d520e9a751c4c31d4550ee029943aa7e3014c9f854bd8186010aa5dc19b030952e604b854906c206e40c754b789224b4aa5ac3eb2065511e1c68374a5df1084a2344a7894e1a6c977862d07a20f8c15d54b387da2f02a58c251044940de81b91aea95f05442e281b4a95b19bc8e254ab83ee2fe61f68bf8a903520491d54a98c6e17da6b1c4411ac503e600180f8a94f0914997523ba0521ce4208923b043152962369212a94719bc12885fca943191c7de5119884e4464a0d549f8d3e1a0aa4ec2470449526e2998660a933084410982432521525e19782b321b952560f281e90229524e00d86c6a92319bc32546758cea17f2a47c5c70c89419683284eea0a3414435c548d88ce1822a45c28b2119522611492bca633153c22c40f9a632120414580f92565521e17580d6a90b18dc2fd523b845248eaa39c6530c9a4d64a395483808a01041758262a8bf13c4a2f54818c5e185aa3fc6c320c151f636191eea8f7157434354658e8e08f265bd465196d51e6236827b17b551de3e58510a8eb15f4283523f81b6037c91f54738a7a141a887d10f0409477e14f91dea8e30c5c0985433837650cc360546f803641f2a36c66f0cbd316e9188c5aa8d7191c7c754698d32071ca33c6d310614246189908d053e084413a82292121475e14f826f23ae0862a32c0dd1915518e337865ca8c312b49555289a44a091c1089289041d51561da8334a4830c3c109523fa47e352ca2a86d50b4e4902a2fc2fb0ca5517600580090bb540961b4831f2049414e13a907e99eb0a7c9d686b904ea1ce467a820e98b747243598c5b05ba414aa2dc29f23230c7c8c854598c8e3b0aa2bc6472005515636a923f0156352a9a1c51b232d47362799343239a1e42a29c2312885514681b93eea89f0c9c9ba523f8666146c5d18225247e04c2a26c01b1c45512e00a842d241540ae83e82a32055512621084f107f9508e0dd83690dd94e5e24393968f4309d4a1147178f421c5aa23c46718e91f2695a83148e3b1c743e4544589324022a21c6c307b540f681e8c74a8831ccc8dad10b0f5e46d463a543f8ab64c629a0d341008550f614e86c4a35709d48d5543b8ab6118a30cc6950c3150e63238fe2a86f1b0c3625435818601faa19c71102c940761b4901ca8630ec415d542f854609caa16c24d008950ae1198218a8530bbc1768042a84f125c8435425875a07729dcc497277148661189218a08b125c822542388ce4652a10c49720ad507e983941da03604f2a0dc427274550663e384f4a82f1b1c24b94158f621152a09c7b124714f9e00d93e6a823191c7b9540f803209ec81a42f5803209ec83e90350ea60bd4138540d8b4e07728c2c4912309502e9ee82310e6e1cac9f7540985961dfaa03c231250d420611890810d89501619991a6a807119c9094bc389e62f0a9d3c4f3274d4ff69fe86909ea3387c00d8f50a80300fc8ba8044a7ff08f43a48800a7fb205c3e78552a7f7007476653f98a7614fc68850a5a14a10422f3c7dd0bcd4fde00e8ec0a7eb12741549056a42b008490a53f38042007c7564c3d893a0a8c61e53f18ab611929f7c01d05fe081a9f6c6710cb94fae8878206a7d30da483f524b8852492a9f3c42724154f1e23393c6a343468482753e5a0fa1d4c8ed47ed893a1fb29f1c50b093a2eb29f0c6650bd94f7e1a68660a7bb0c7c2e053db818600fa9ecc0c300f94f5e1b48270a7ab0ca486e53d389e6484a931c6471bdd492e9259262a7a3109c6e653cf8852005491e53cd8c8e3a229e5c041279300fc21082290d614f1e2489338a78b191c73353c38c8e3d725dfc4f3177d4f0621493a8a77f10a427993a4a77b10a420853bb885648f29dcc54f210d4ede21590d8a67f4cfc02153b58b76171c25853b3a73e00fa97ec6c708524bf299cc42724964ce29d8c4291c054ebe17083e6a3c347845d547958a161052207c4270f2a103a9d6c29f24594eae8f09342a447488c3c647c18a9e1f0427753a98f2a4e8a9d3c01f274b0ff488b93a38a16104a9d0c4f30a16109c00f911aa73f) (ReplayFast.packedGroup 6 0x1d4543883b107a2a348a6814f0a8614fc542840315160fc464a8d4d0a1610746a1406983d60794034806f02c202a40d581b1018602b453e829105ba0e54a7d41b180de058405481ab06a207940d781b1072a171447188e5262906ae0f280f501f62d5c0d6839505ce01d401b8211051d0586037806903d207ac0f2827502c20e4c0d5887710f22934061905d035d06ae1c980fb29ca06bc2bf919482c301bc03481e903d607940b080c3149a06b41a8811f01ea193a0b0c06f00d2347c0548351035606c40da80f5028203f40d680cb00721d6c0b094ab2a0106b60f581e50ed506ae054806f1a3e15f42bf88e101ea06ac3ad81ac91c315fc2be85c501520d440378d1f03d607940a7811f0eb61dae41d883d00191d6e13a81e5006e00e4106840307ea1b943ad83f111f223ec006475b920223fc00646e591ea23dc00640a980de07940f4887910ee5174006406f80d2347c0f481e303d60794001804900de02a452680c901362b6c1368adf071e4df440040a980de09d403480510092347c0f2835101520324065809b006e00e46b4816105aa1b940d781b1072615f41068403060a0fd41f88759970e09b45b846e580d202a404d8351019235a402480370282543c1e583b522021a121facc2904f6331a182cb8b04da2dda16acb7304da2e22054c06f00d201240f581e5035a0e3c1c98a9101522a1c2bf82d5036102a60f281eb00d201bc68f8049035a0e3c541826d14fe02a45448a910726014416a916503622a342be857915162a3c27384511ad50b560f281eb1a3e2a0c1368a7f15020f141e080e1028203f43f78a8b14f61a4c0fd81ff903a1dac18241ad8b6a16cc1e283c103d607940d781b501c203ec07e857f15022a2c5438a910d2620743b587c7060a13dc0fd83f114f600f4542406f80d2012468f81e903d607940378a4d14fa0e5486a86e5150d01be034804903c603240378395051e44049538d6907ce0ed4342409d806e03ec108406f80d2027406580c900a201240f481e515b20d4401b80391ad201bc0b0c57f0362123c07e840680df07945af8b6116ca07a456c806900a2012468f831716c607fc1b4806f035a04945b48419081a34c2037c1e5169e2d940f391cf00de525437f870f02c211441078cce83ff3074659846d080a32b20d6cc19193211b42028c9480df07940f48ad903fe006400e8b5d01f63052034cd1f03ca0c5c16a806f15d600dc01c81ad028203ec07e820d07ea01a43ac8b6116ce1d6c2018b6307e230a464a8cc70032473a3adc4df0eb60f5c06a475983ca1d6413d8c1911c22d4c0fe91ce91c308048e7475983ce07ac0f28ca3188e323c97b949487eb01bc16a8aeb006e06b407d820d01fa03d40a0803903ca0c5c5ab875907d2240447088f711da07ec6478cc707ea473a3acc1e500de0b5457581ad01ea2d5c01b80fb041a05041a88d1f001a531c47588df266a07ec6b48ca319820da447841ad85aa2bac01c803700de0d4468f81e518ae015403480cf00ee35a40d68759079606cc2e2814f023e23c41368b5791c6239400648f191e223cc006475986a235a42db83c703c6079418b83e707260834a82826d11e223cc5c48b8716ae2e343ac8b7aaa0b0d440f288e311ca003408f864f81ee44a432741ad95d6315c067806905aa53ec1c98aeb18ae0b5403480cf035a53ee1a881e303ca06cc1f385c50762053c47488e72a0d06b616a8aeb18ae01dc01c81ad29f51d6600681fb0eb2047c64783f3239d53ee329853f25cf10142834c57835e06c41eb85c701a92bae5758c57035e06c41c785790d0d315e57581eb03ca01bc53e82d506a2347c18b814101f603f497390f714fe09b4541838f1ad206d462b857f150d4b9e0f281eb150229f40f481e714f608340fd8ca3188e323c97392f78dfe4284387809104da057a575c1eb03ca20f441d82d525ee2a1c0388aeb03d6079497b8a8700e215fc0378a7d107a0b541a88d1f27324dec1e583d7150609b453f90f705765414a6352f783d6079497b94fb150533ae0fd8cd498af07ac0f28a8b08ce00f41248a8508060fc462b829d19d54bde03782d51a3e07940f58a7d04da29fc87b8a7b06a24bdc1c98a81041a546a97bc46703c65384305406f85aa0d4468f81eb03ca09d41ca90d515d220ec41e8a870dca01bc97b85c503524c56a83814ea5ef07ac0f2883d107606cc575c0f500191b960f581e5035e4bdc07080fb01fa2a3c5408a8b15221b9485e8a828dcb16d42d983c5078216bc0f58691102e20743e7876b0f8e0c0c27b836907e23074372931485ab07a40f581e5149a0b54574c39500ea539c2e381b485ab07ac0f281e9149a347c2db83c7078a0ef42d781e300462b64a7d8adf04da2b6c87b83b105c20b0415d8ad70c1a0854a8e83e707262b740fd823b0e8e20ac3fc869905aa2bac30f8ae8aa3b07940f48ad91a3e0d343598add2a3707ec6518369198154661c78374a9cf01d48be427f9a3e07a40f2827f248709b456d4801835e490c083475b80ee539a13fcd1f0eb607ac0f281e9149a0b84051805504fd1d6e0f581e503d2293426c83cb07ae0e541c780d515b22b7c03b826d15b60b04310860a84ff16dc1e383c103d2078c0f290f707620b0415d862115ae0f9c30692b515d22b7416a81fb10021d6c13f5517876605b42ce94ff03b9)) (q (ReplayFast.packedGroup 6 0x3d42d983c7078a0f040f481eb004608ec218821502e205bc52a8a51149e05d452f416f8d0a05bc1c783f482e31a140b7838f086208ec07a80691a3e07a40f5821f02e209fa342c16f071e0f5c11d80f500de01a41d98d1f03d207ac35990f70d091b2e0b481de8d6703d40379400886303d40378069076610c436587450d66072419a47458d9608ec07a80691a3e07a40f5838f07ea20d4419827f014a00321fac23b01ea01a41fa8d1e82e302640b846cb847603d403780690766347c0f481eb02de0f5c1c794310d0b09fc06a85bf03be05a40b8416f80d210c411d80f500de0ecc68f81e903c61a1435983e702d202740b782e105be00fa218c23b01ea01bc0348d1f07ba0f541a794010d0a10c2359d4ed035d1a160b58800886300fc1fac09f01320b560f48171813a05be0b78171001909fe5298a5104da295a11dc0f500de01a41d981e3072a53e40d8c3dd2a260a3a07ac0690766078c1a88121066a03d41ca83e7049206c20dbc23d0e92204207ac06f00d203d40db8169041a0ecc1a881212a1908361f683e90c0a18242bf84dd091d06de034806f076604840ee85bb0b3a06b62d481b5071e1a120b9c09f2a1d01be03483b303c601bc1a88121034a05cc06180cf26d207620d2c1f7066905ce034806f01ea04841a883b31a3e078c0f5817303ba07840b581a1033640cc42983e7273e0b9416f884504da21220b9c06900de03d409083510766078c0f585bd0b3a169c2d19373033603ec07e81a703b20f9c819905510be4a944318865109a0b7410984e7108233ac42240f582420ecc07a8167228216f40ee406f80d20ecc0f481eb00de030c0248835007e20cc006812702ce07742d387ef20a901be037807500ee18220b8c87d04da22020b7c87f04da220a04ec88911160032037c0690766347c0f481e303d6545401f8a5121ee294c13694fd14ad01a60f4806f03ca07ac526809d00ee2b8c03a8ad9019e030c034819b034221e443b8d1f03c605c40b78ae715be09b413f8adb15ca117c1d881ab057611441a686b3190a34d456e82ff199d02760f481e500de027495381eb149a05cc56c82e703c60e541f383b51ad221e443b806902e21a220b9c1e503d201bc43c887700d2347c0d2816f15be05cc92141a584ea083c04ec1e503d201bc43c887700d202741c7823a82e743dc89087ee813b01a403781e503d221e443b816f1a3e01a403781e503d202740548ad903d6293443c887703c62b7c1368adb03560d3c0b98ae122ea05c4a2e907282e7108402240a9872a0a3a04ec1eb03ca07a40378a4d1a3e0b9c1708ad915b609b456f806903ca07a4037887910ee05ba037c06903c60d44037819d028205cc01b81ab035a347c034806f02e6066c0ce809d0c9e06940f18351035600e407e80fb0296067c07a81e51ad21d64054875b031e137c0c580b501a905ce1e085b300de03ec0f281eb15022a441e280e102e607e4106417380de03ec0f281eb15022a4441e883b028201a40ce819b01c206dc0b7817314fa0b9414741b78b660f141e081eb03ca29ec0db8a7d03f608360ff8690836f0d4414783cf03630b74a8741ad879e543a0b9c27503d601bc07e81e5151603ec540883d1076050403480f51a3e07a418b8a8304da29fc3f78a7b041a07ec64781ad02e2013c5478c4701221bac380811b09ce3352054c1e502e6014c20383f501520b520d5c3b1275d069601c803701fa067c0cd80e10b6e16d42d981e5004606ac029804f29c62d3c5b08b6716da178c0d284310d961e7a0d2c3ef07e22d8c054c4df091d01be054803700de01a40d881b70e8a08440d2474586a2079429f857d029e45cc08f83d7072a2d5c02780d529c60c1626f860a834b06dc0d880a9007201bc034840722ca07940d29173072a238c4728171060a137c247805328e506968b2857f0af20694182864f85ce0a3a182c1e516d22d845b18b6b2a122d9a0dbc0a9006e01bc1a88069072653d40db85c7029e0c540f1820f29ce4a4c1d492ae836302a401b835104ea06c41c9820f062906c60d880a9006e09d4106803900de0d440348d1f03ca45cc93b85c50b8e15f40a78403023e0fd43ad8005000e05cc02792470eb20b5616a83f1060908ee0b8868683630e3c32681618cae1a0a054c06f06a201a40f581e5004602a453f816107ae0e541c98a910ca614fc0a781e503d62a0453e83b1107a20ec2d983c7078a0f0489090f7057629ec10a817583f608ec3a2869082e305d40b8800c82c30ec40f1927729c20f9c16e860a815301bc8b280691a3e07ac0f281b102c22a1401e80a882c345cc2be92770842100c0b041b1872a0e3c53e826d150505860f281eb151a45cc2be950b151502a60f281eb22ca2a3441e883b06a205542d983c10b5e05bc9cf8a83023e09b40d68a7d02ea0e5454791730afa2a2c54884e70aa21f3c40b869080df01a41a8916500de02a468f81eb03ca058441d883d229a05bc9cf8a830fde09b453f416180d20d448b2806f0152068468f81e303ca00e406780771ad20f9c1d8816111e609b4474416183ca347c3ac82d500960d440b083050a7e053c08f914d11e209b4473416189e20fc42018d4d0c8e34b2054c04b03d6079453e88e311ca2da401c8077229a00345b08b6302e203dc5b58b6708065422037c06922ca0d440f581e500f6) (ReplayFast.packedGroup 6 0x29cc2ce8a7509ce327465a8d3d292a0da45de86fe82df01a4035811b02420d440f581e7076606940378127014a003407b8a71062e087c12280b10b4e077406e817b22ca29d453984e7193a322466a801d239d029610a806b023604841d9806f010e0d4403485b7078e0ef42d781e703d60294053804f0132299ca878a6f25ea0774539803d0b5229ac53c840d0c2a127c155875f0f79059e155875d105a1a62093c839006e027c11140c9881a10ba051c40d093d01be03580691a3e16dc1e381e703d60794011806f01922984581803729c62bec58685e3024e2c1c99e80a305ce2bfc57e81670e8e1fe431a4167878e0f1411e823f053a09ec60841278bc607ac0f281e714c216dc2da812716260ed40b38ea3202e2bfc30682e10581059e3ff8779085e103432d8b0a824f178c0b340c980de01ac1a880691a3e0f1c1e283bd0b5e079c0f58023076604840f0929703b206942df85bd0b4e450406e816f019205c45358a6f14f200f4531817502ce049c17182c12862183410a8699047a1d2441841678b6e0f1c1de85af0c1e18cc6778698819301ac09083b303b207842de914101ba49542d3841f0b7e0d440d2929700de01a468f81e703d6059c01b94e301aa45f409382e10c5605e406488c316522c7c006826d02fa2cea064c40d019105e64658b2116560034136817d167903260f38c5d1aca03243078b3082cf10840b7806b02420ecc0f092550b4e107c03481e703d629cc537840d1abe010c62e80691a3e079c0f590f704a2059c533416f80d604841d981e10b7a49542d3841f0b3a0d440d281d9252e01a468f81e703d605bc01b803d21ee20e45398a6f14f229d45358a672682103430a817d00a635946ab8a690c5611441368a6d0c0229920b7c06b02420ecc0ec81e10b7a450406e85bf06a2069403780691a3e079c0f5816f02e220e42ed417586a2543a0b8c03901aa45f445d82e1163a0034592826d02fa2ce20b7d25500d604841d981e10b4e107c2df806f00d2347c0f381eb02de298c58c8b1701aa10341708c5d01922c520b7c42100d604841d981d903c216f48a080dd0b7e0d440d2806f00d2347c0f381eb0bc6049ca718042824f29dc46980d522fa00341708b2302fa2cb41368b3e80df01ac037811b076604842d381e0823701a40f381e5114e22942ed4091809a0032037c06b00d2079c0f581e500de049c0b780391606106c037809103ce0794034806b03d6049c0b78b07161614e40929165006e2bec06780d11a3e0f1c1e283bd0b5e008c0ba811b042a088c11e83b102e20b020bac5e50cb22c3a0b8c60d0e861d1c86887f9202e2c3430f86991625046e0f281e7114e22943d18b0b03d20c5ca188aff02e2310c61f811b0dfe1c3c0af836918a505c60f18497053a33dc026847f29b61192048c1e700d201ac048816f86a20ecc090925503c207640d288cb0b7a1e8c8a0412794c24954539406f8a12107c035806903ce07940378b03160e1034048cc5d1a3e01ac0f5806903ca079c530803701922294453831701221bac3808711024e45346578d3106d2057a093c1e903ca045464b40c985220a741118cf080df01ac1a8806903ce078c0f583b3024206940f081d90b7a16748a08d050f4620e40678d7680d701a468f81e903ce07ac0f28ab514960ecc0379255159601ac0f092970b7e16742d38acd158e049c0648ab900f22b1422f8451193205bc20f8d5682df142c6b540c983d201a40f381e5156a01bc1d9806b03b2347c92a8acb252e07842df85a7024e012c0f58a4b019e1674566815515aa16f42d983c7078a0ef42d782750106032455d82bb0582085420f860d0d3220a441587d10e8e15442738ac921ee008c55b8045047a177488440c983d2079c43981e5156a21d413680c91581059e14e8cf0824f079c0f48ac715aa07ac52594e301aa45f456782eb05c22ae4307862b187209ec1078cda80d701a403781e703d2079455a925515960ecc43981eb149621d4093800d02ce2ae4173806b01aa4cf48ba85bf09be2b1c20c8ac303be2b14206805302fe355c2288acc82cf07a40f3806910e621d40f28ab5024e347c037800d03d6292c0b384e302de03541eb82e1157609b4560817d217905be0f381e903d601a45258167007621cc43a81e5156a049c68f806f001a0ecc067914d00da01340ef8ac50b3a169c5668ac708a2318c0b78abb06660aea0b7c291053a088c67b416783d2079c034887310ea079455a81271a3e01bc92a8acb001a07ac5258ac3008a0bac87b8abb04da2b0487f85bf0b3a169c06a8acd158e1064036804d081a2b142288d5680df079c0f4806910e607ac52581e5156a21d404c94ff03ce07a403481eb1496079455a809f1576347c0378ab904da2b041d991a3013221cc43a800d02f2077407ac5a90d0103260bc800c80df079c0f481eb00d2292c061806f07aa06c2037c1e703d201a40f28ab5076607ac52580c903c60f9c1c88abd15a616d42d983c1077a16bc3488817103a434486b869722762b5432b8ad080d301a41d9806f01ea000c004800b024e059ca8b81dd0b7606b20b4c21f016103d603483b300de05bc1c981e3069a0f9c0b880c902ea05a40d582e71a3e53f407a82d482eb077c2dd81b482e3347c03494fd07660e4c0f1834d07ce03d40f481eb29f200fc16f827e82df)))) (q (q (q (ReplayFast.packedGroup 6 0x125c0f681ef03e21f940458aff00ae115c233805b25b230aa02bc3d907a2152434393e501c6015c6418c2b08be0ef21bdc2750c661bfc38090a90ba6115469d837b07360a7414a87a90f5633cc814872f00ae1af2397c1ed03e21f942088be103e607b40f181f1084200a42678bf10182011c37b820b07920d0c5be47018dfe07c40f687e504ea119c96c805b184630ac8ed829d0e9a40a439c87008dff07b40f78b2901122c1a319c27503e607b40f781f115522a2452d8a6f053a33cc319846725b2308c236805f0dfe33b2319c3df03da07bc1ec83e307a242a422a836102ae1eac653818501ba1af40718c7888731ac42e185d509660f44998824507be07cc0f681ef07b20f8c0f88d1b19c2345c62784970c662a2452d843900fe119c600904308aa1084284810f0f52324439c8131062e086c114802d008e2fca21ccd17092e07bc0f98a6f03da309421c8aa708da017c68986ff880a108491e46338c66125c0f681ef03e21f940448b070dfe309402d843917291bfe0f981ef03e21bfa319c49703e607bc0f88af7155218cc37fc07f08ce3004210802900822fca319c1f3155207bc5948c2500b62f1421cc6010c51091635880730b860f7c0f981ef07b217541f183d103e212c415e92cf0516091468d8d2919c2345c6278c2508720aa45948aa90172016c5f992cd18010916039828b0b86175435884b1259e0f8c1e882bd04ea07cc0f786ff048a18cc6b38d0718e630ec24b829d0e5d18ce12283e307a20af40f981ef087218cc6258c13053e1cbe594805b155118ce1f183d1057a07cc0f781f10c6609bc5948af715521d3402d90290e72308c61587018432338c95f46ff8b86175425881f51ab233e46ba8c65093a0aa44b686fe848b091462f930b1acd1bfe0f681ef03e2356467c8c65093a0aa49f28b2915ee2dd481180e3021a321c8dc8c9a8df32ee4551808b16dd1bae635864718a91ace02780ac8c1f0f442e183d90b96183a1facc4f1896315462290251881000e00185c30b96012c1fa46b187d61a1234cd2db1ad91a1686380728c6b170c1ec85cb07a2037c307463387be0f641f183d105460aa4670462b837607b45cb8b808873125424c8c5e87eb15741de43e187c209ba039c07307c60f6414792d9000a001c2ed407388ba0f8c1ec828f091601cc23385d103e617540f883f517ee10e4020803f04a21e3c22144399a920f7c0f983e303e2010401f842104c610e46a28c010d76316424892ce87eb11741f183d9051e122c664801308ba09d423383d907c60a3c2458d491a261b1c83e87b10ea60fd2307c37528f517260f681f100164b022dbc5c9008d16d666b8647198516ce08282fb09e22f5a2d7cc030c8e2fd22a9d2d71ab9140611c8233197913ee0c38374893f30946138c1b183e0da4a19423f83e607b411f445d843e0f641f1828f0b9617541f7848f28ba0fb40fa83d907a20034037845d08ff0dd43434465803e006c60b421f8516087a22fc0dd06e90f16189936c85ab2fec60484291ac108fe5c7823f154a023c542423f83e607b4557421f843e119c2408601047d087e1f7827508ce170c2ea85cb089e123c145860100e60b543c7821f197e332c21883c5189212cc24b85d3052218a2218c5c303e607b42ea80ad015e0adc258421f8f1e01540f981ed178209fc218821f056e02b210fc60d0baa0fbc2e88445089e170c0f981ed096618a4148821f0bf6117c47b885713ba273c045931e88bf4b145fd85d318de125c6b0421f804208a410f86b1234e4b12218c44f0b8617541f183d109624b3c16082230452413c35887330e5e4b143d7902707eb115c13883c18a920d8434343bd8ba2170c0f683d90baa0f443438d7d06e90b562e585d507de113c24780730c020a2c13a846707a20f0416a93310c5212441de8cbd197e4c3462443bd84ea008422a87a70e561e24104945f07fd0b562e585d507de113c247807303e607b405784670baa172c1f7844f091e0a2c03983c104ea124425683c70522174c65f82d507790f1e0f981ed01590f060f981ed07c60f4415e80ad04ea0f7c1f183c505aa09841e043c5997e33749858c488783170c2ea844f096e0f8c1e882bd07be0f641e08d2917e633846278499055208bc5d043c187824c2c6078d07235e419c8ed43c198e62f9c625829f23ce46ba1dec3df07b20f8c1e88bf319c24b1496542d584ea09fa122c24518e6312c155c29f092a174a122c4972616174c14e8d06847f09d4668827f19a209143c78bff07de17442ea84451ab210a43588229047208fa13fc1f303e24f2a122cbff19a20f7c1f1826119f24b2c210842d047f17ec6b8423d828a13f4082423b89f614042eb41db835a43741db83e683b3109c88d41b188da40fa0d6c22505be43720d5c249055a088a0bfc409088505f629a901481b30bac06c417b9cea39ec24a8e7282f30f341e5831482eb0ecc09781da82e704bc0ee414f86ae03ec0a7417186720bc4181416f8b1a1a5c4128690824f14b401585e50df202fa08dc5710ada27b2052c5d7096215148e2406f87da447a035c4510ac61e0c3e8855280d301ac1a8811b0766048419a806b023604841d9806f06a201a401b817280d301ac08d812106a207ac0f38069076606940378127014a003407b8d1f062e29c40b7939f2a1e037414892f503ba) (ReplayFast.packedGroup 6 0x18d4032868707b20f4402f837503da07bc380405f86f601943438361047e017c5f38c49189e003c13d907e80bf08fc1bd80e300ae019408583df03e607b40f181ef07b20f8c1e881f10f3e0aec130805f17c633845f98cbf045e02e454b8a63149e29ec54a8a930ace0e140ac858905920a9438981c3027247c202fc3e306f60f7c11f879f04c20f4415d877904fe038c02b80650d0e0d840f981f10dc632f45f6805f053a02e46658a9514a600b43b5843515491b8e0f981ed03de09ec13887530e961b8c395874517e20a7454c8b5b1636016c69d474584f6170c0f981ed0baa07c405c875f229e46c453e8a511526023c14e84670236340c01684b3086a1d1221cc1f31a1a330c5fa843919cd1e7e37f827e847f1de413f80e300ae18d421885c303e607b42ea81f102564544096803f0966142487b8c551a6608fc821477981c610c469b4439853a1d7a13fc5cb0baa038c02a848f06f6015c21881f31a1a34dc6978cc318aa2a74236827b04fd0dee07180570c6a019434384310ba207cc0f681ef07b217542e583d10ef20dec91883751a6e0ef45fa8d2f184e061c027848f08da315493380b9089a34fc2168aac86f7038c31a81f303e210e401f825b06f510e60f681ef01c618d4032879f030e10e23cfc1f5000e1e7a3bcc1f501c6015c1f4820f0ef2091c989879e80bf125c14e908300be1d323cfc0e30c6a019434384310b8607cc1ec85d507c60f4468683751a6e0ef467392d517ea448461384b31a66315415d8497053a02e4554477981c6015c10783e903ea18d4032868703da0f641e881f102560dd489090f71a960dee21883df07c6339c96a826906f634ca280c76b0a02340a3b5c22f04663362071c0650d0e07b40f783d907a20dd43a180e28ebf02e413d8a988df307cc0f686f88ebb29cc550806315651d6e0f981ed03de08fc553875b17660164593475b811202345ca47478a92115c22c8491047d091612290828d6700841034065886210e42ad87471a5e1d2421c855b08621d1c6978d3700ae34342188cc303e607bc86d8c27003209eca468549086207cc0f684570f4e1ec436f86c900ca09bc14886b30a92115c3d886c904de1e9c36f81f303da07c462a914f1a762fd40468b6322a243945b247478e8e10e213fc27f17e91d1e2e585d50e8e0fbc247875980ae18223a3c04b043d16de233903e887310c40f981ef0c1e10e4026847b1a5e087e0f981ef271a087c03f4439886234340f681f1184e1d1c697945d00361d64699843917ea10a486c8509025910e62188d33003651740f981ed03e204b4284843919ce0deca3790d919861ccc210827b0b6d1d66a2e92d48e8f183c3a3827508f218223a3c4310e8e330c3a4c1f523011d1e2188c270c1e0fb41ec81ef07c607c40fc828f0e8e036c8654747886232ac0f78c7f032622ac2ed42c398be33cc2e181f303da17541f183d11ace0b0c25c82a90df11d160f981ef15362d0455680591769021602b80848e870f641e8805306e91bfe0fb918086f707cc0f681f1025604b401f83170a12096c1bd46b1802608bc81c4685a176183a21cc1ed03e207dc19984390255172686f85fc8863191c2188c030b9207b40f8812b025a0c5c19985090a3633fc6ae81f303e200fc020822908421d02319c50921b110c621885c9801210e685d86348863191c0f681ef03e204ac09683170666142428d865919fe357421c84312196322a218c6471a420f7c0f981ef07b20f8c1e880e1002210c485d847b03ea30d4147831519ae09ec17f89428873357401185d10baa11146a784290e8208a411985fd1af110c63078d21175a51f42488c6b009e4b3a11fc1f303da08fc218843900c629f40478a98887307cc0f681ef14ce023c530443183da07bc02e808b00b62bf211fc11b00b61bfa08dc1f303de2a7c0318a6e80e7192432e405780e6015c358811b0c6610c208dc6850d62170c2ea84b3047e015c03985d12462175422581f507be07cc0f681ef07b2172c1f183d10bb61a6c96983e9001617241e28507087243ac30089cf10ae22ec47b89d313ce275c08d84c50a420e9a342c6b10b861754259823f0c6e4b4a11fc3e307a2170c2ea86b109621d0c160805700e648c491286850baa0f8c32285d108960fa421c89cf12ca277411f861318e51d0e039931b218d1cbe3978bcb021e2dfa397c111021a2e42380c04f030d10e621c82d51a8918ce00390c680af015c003868488bf119c5ed443985aa35442158bf686f70f7c0f983e303e208a413492cd0e81091681091ee80af015c12281f303da07bc1ec83d1015a02bc148849106f610e427d86868873170c2e5855d0a9207b40f7818506c241ec96e8d2086f7002c342424580ae07cc0f6930900ae1ac46ac8cf9048a326c68d903b0e9a1ce410e831f1a6d091668d827503e607b405692cf0522124402f908e81c7037c0c3405f83da07c48148739082a0874284947080af015c632843919f20a7413a826f00ae319421c8cf9053a1ac42e185d509660f4499882450e9a1ce410c822924022ffc11991251ae1015e03986b107a24cc42e185d5096610e4375827503e607b40f781f106f6125c67991db053a1d4c3d7805714fe299c529805f08ae15240ac8cb127ca061c07180dd1905017e13a846725b230ac02f93e480af476c3a987af053a)) (q (ReplayFast.packedGroup 6 0x1b1c3d883d9012635b43de8d2080bb07bc3bc811b00ba016c58f411980a2013c04281ed03de06140049180822f50ec02840038006045c699800303c6045e08b80050585045e284823f022e043c21c81830232170c2ea83e307a20af41e384b7083d046621c81f1010a07cc8a8805101260f7c0f681ef07c60f448cb805705760fd4134820f21b60b5453d8b5115f62d3c36380590f62304c0468118830708fc088810f00a2017c1ef81ed07a20cd42ad8b82822f142408b818307ea0ef421cc1f705850ef602b83e307a20aec1de43f5a3da02121dec1f1010a07cc8a8805107be07bc1f1826921b6083c16a8ab7149e2bb457790c300b24aea0c1c05103da07bc0c1818500120b0a0c1c3f500a2060c1de43f5a5e2021208bc1f303da02bc24884a901261b1c3d881168233116461640038aa60144001808503e608fc0f8915107ea10e42d78119026e0ef406e8824887302140f781f308f6309a08cc4a907ea315405c81f303e2046402843f5810a07bc0f9847b095207c48a8805102aa08fc32383bd0b5e31ac6188cb7017204dc08cc55b14b9000e028809303e607b4001804f0d8e1ec40578491022f045c32384591ad9045e22c8d368007000c412808500a203740f881ef2195000e2a986eb03e202140f99151047e000c5f98d0d02320c7ca6a82c2800707c404281f322a2015c08b836107ea000c9c64117812608fc35c86fd0b5e04dc08b86990d8e1ec43cf845887eb024c11f81f1010a07cc8a886b90db21b1c3d8805707c60f4434385af026e046418b83d91ada30c43a380b90576475401743d98c8e34dca46845686f7351c59a42d58a0230245f6823117e10b0e8c0808480a3183c02f83df07a20b5419a823f0ba2170c2ea83e307b20af4161840b0a3a01441bd84b908ba18ac24e8d7b0c8e3502028c1f303da014405643d9810a0fa402f83df07b20f8c1e885db213e001487584a9094d0b0e30782d5047e0b0c2548d331a2e359c679902519610b0e1f182d507a20af41ec823f010a07bc0f9860f08f6024c0f883f506f6119416191510d0a07d414787a7087206ec653874b23210b0e02f83df07a20cd411f8d33258e0b0a232c08508f2183a1bdc05f06f511761f183d1057a017c1ef8335047e31146538cab0e960c7c37c43f587b20f441ba86870a92024c380437b87ea31ca16ac1f70d09024e04281ef03e6024c13fc47b00ae436c1bd415f8a0a47fa049c15f0125087e3d7923882bf1d2404240938b6a00642b340858dc6021431a821e810b024c16a821f010a0f641e883750836116c3434093843e0214240809308ca4d1c13f4093843e0214240827f02be30dc00d80930b961084981409384fe08fc22e821f05aa12a40af8c6f010a120461b801b0d7a42840dd85d10baa113460480b92352024a0afc45d043e021424082d5095209fc233944b0b9210849818be517ce006c0af8be90b921084981827f010a119ca25821f090207bc0f88be50036484c278945d0209172610f8085090209fc233920b0036159e6138647186111760f981f108ba2fac020827f043e02142408567183d117610f82d5095231140428481183e119c37085c918ee087c0428481183e09fc22e908d194a09ec65445c985aa08fc042821f095231142408c1f01720fb40f981f1026e20cc2ed456780364d1a16ac2d50b92087c042848108ca09fc23381f303e2159a2e4c21f05aa0fb42e883df0baa0f8c22285db0cde1722371d0bb043d1196042827f08ba008400d801518424c4c5f242d5843e0214240827f08ba0b54010801b08ca423461042d5810a09fc233920b04fe17542e8844326060b522e5c27f2586021210fc08504fe172c2ea848f0006087a24fc46720b1118e1149092878b018c52842a583e607bc0f883c115720174525415f847e1b04388815e810b021413fc27f1a5d0216152802100360f1404284651842015c846408583e607bc04243c5854a006c010801f104a1b8c1e28c20854b08fc1ec83e307a21d64a1d846300aa127c15281bb0f4e0a3c1ba86870a921d7c0c98825078b51741e242a58eb250ec1e883d907be0f8c152449f8eb2127c02886ea893f1d640f981ed07c60f440f884610922127c63584a90fa23574363879d082210842148427180635e40238c8d0159127e3ac86470e8a08fc323849f0a1634ca24fc75908c212445d692d688c71d643f7823f07be0f641f183d108c6304c25487cf185612445e48c3488c750ec02f849f0d0e1d0c231449f8a92127a3f7c759009a087a3d3c7ef0f4d0f060f781f107822b12412cc8b0c8e31fa152c2a519550f060f981f115ea016452c415f8376057c1e0875e900309d430447ef83e607b40f787ef160a016454347ef83e607b40f7806300ba29823e8c05125191f3e02892ce8f7b07cc0f686c7210a1ec41488459092202ca3d3c1f303da07bc5b18afd00b629f23cfc08f21091de60f981ef15622edc02c8b428ed709ec90b92868ebf06ec919474b99520a7c65d474589523152380c05f093e304a371c1f303de457231ac0090779159e9a28040886309ec13743bd83da07bc029855b030d0dee0f981ef08f6183a11fc05f047e324a152c647197109fe3238d4e847f191c64f41e38c8e357209cc0eb0001038e34d934880cb126498c405f88620194071863500be0ef4613405f81c6) (ReplayFast.packedGroup 6 0x2742bd80390abe0e040cb87190e361ed441087e113ee282c22884bf08dd16d604e857d0aea00e42af8a37119a0e0c68c45afa2ae06520cfc6471d7900e601c8653007215ec2be857511661a1c304838d0d020ebc0cf44ff83ea0b9427f458183ea13fe1c6828e833f0dd40aa819e88f702742ba8686887707dc16e82bc833f00e44c5899b0712157c1b8868f0fc2250c410815b0e3601540cb409d8ca600e62e285bb03ee07d404e80390c960d640cf84ff0aee4bec340838b075e0c541ba806301c2055421d847b0c0a07cc31f82ed0a02160471386471c4916061188e4b0c8e38da280c93d04ce22a223dc43b09fe17142dd81f508f607cc711447b8c8e10ec27f85c50b7607d40f98e20887702740cf81f50c960d6427f92fb07160c542bb8681075e018c1ba843b007207dc280827b08f63d242b3c6471e8511ee0aa80e108f5140607085010c95154e3238f568a0353540aa847b8d02181417782e305da195c23d805904ce21b221dc03912b2067c455838909fe15dc4a9809d0c960d642af8009000a07d497d86810fc20e2c1d78821062a0dd438d80e10876061a27fc0390c11067e04e864b06b207d41c98579062a067c25bc68706ea0ebc340447b915222dc10b88ae88cb00f486f4039872202740fa864b06b20c5401c854908ca16040ad4465872217142dd81f508ca07cc147446588ca180404e81f50722192c1ac83150072038423d85c50b7607cc17282dd05ce079c2af84890332286451d886d127a1abc268847f145212dc27f89e1008617ec01585e31b1913fe2e3930f02f912de4bf886d147600143148a0b016202343098e0c88cb18042bf80390a920e442e285bb03ea07cc244847d2192193c14782c705ba119201cc4b7007215fc2bb88cc807307d41c8809d0c960d6418a80e108f6157c00480050812056c0d4807f020a231445e8603007213fc45c44b783ea0e4404e864b06b20c54070847b0abe00240028191020a12dc51b8a190aee439c4fb815b00fe180c01c89e109ff14a41f8847109ee1f1c3d940398b8e171401c85ef0899056e0fa815a896f066423dc39103ea0154864864f051e0f3c163845d05ba0ba407086030afe15dc244847d08ca12dc51b847b04cd12de1c88055219207d4327828f079e0b1c16e82e90c0615fc2bb848908fa11940f3809d08ba192c070855f08f6099c50c886d14761344357868108fe1954514447f8b0a139c29094190fad11ee0aa837525f511962e385c50b76233446b88a9106e22bc46884d12646207c36787fb0c6245fc3ea860d0c2622e42ee88c1089a12dc0118087017d02760fa857b013a0154232839102b7180c174828e813b15d42be857b000a4d640fa86090c06140c32492e907220ba41e68357051e01fc04e88cd11ae21cc46a847b264502762e385bb0abe002400281e7013a056c4fb8a3714861ab4298868706ea05540c384ff0d01056e2af83890d22208438d819702aa11fa04ec009000a226445083890d22208438d819702aa056c1ba809c89ff01ac50584f98142187425b406b8b0e12fc03544a98c8e38ca253cf570903191c7a7447b903a435c33444658af6182222ec1f5265910ee3e98195128e055421cc3ad21e1105e1a485e10cd50fd628984b887cf0b6c05f43e3839204b208ec31f043a422c08e43df81b6050409643d98492093403143d389a610ec20243d18d7e09c21e3c8810cda25f21e2c01508524e921e0d07504310ef626a84e125a508ee4e489cb0bb5000e001823a85ab000ca7040a580060292161c00329b90a96001937c83b7000c0ed427f800653e211fc003293107ce001939683e3000c94441ef80064d9a0f6c00309f1078e00192908313000c94941838006496a08fc00307a5046e001904c8233000c8164117800635da07bc0031ae5038e0018d6e8173000c881409380061e1a042c0030bad018e00183e680bf109c83b405d85d249c202bd4b126ba047c1a880f680a301e427f402f841e084420284070c0219242ff4003810a07bc0f9827f010a000c00291808007000c11f802f0a16015c04986471a6e4aa408d8c54805f00bc02b80930d8e1ec4233805106c21a1c2a484571ad9014601784670006015c04986c70f6235b4690923908aa42146bd849101c5000e001854900a207b40f7945d030d015e0428479005f0464375802f012608fc02b8c2b1862142c08b92a91859015e017811900a250ec02f85d10b86175402b84b30f4e0174045851d047e1e9c05c810f03e607bc3ae402f80a2024c0f681ef0816000c2a4818906c2060c01781e300c6421496e4063822e015c3d38093047e1b1c3d8907d0ea60a44044808f0eb602e408786471a1a07b40f780510816000c2a4818906c209c469b808503e607bc22a806314e6105c20241e3812641f43a981ed03de014420580030a9206241b08c25210610e4611402f986200bc0c140b983e607c41e083c5054900be20580030a9207b40f7805103120d840f8808503e64544049823f1a42300c05c92b9210a0a4414e8cff044608a40178033026e108466f8c8a83071bac08cc051012607cc0f681ef009e04640c48361015a0a440c190851a41060e0f681ef00a2013c08c81f3015a0a440c483610c8e024c8428d0c8237014402781f303da02bc2488093179208fa08cc11700ae024c2a4811906c2))) (q (q (ReplayFast.packedGroup 6 0x284259406980d20bb4322857526ed01a61ae82ed0c8a2a6c300853d07d60fa49088a9d0016021497380e1020601a401b80d9256609aa034c6a50c020d7454f8069071a1a0a034c6a505da018c034816f87561a0a034c3970d4a160c30692530c5a167c2cc866307520cbc134806902de27e442c896911f627cc4dd808922a905be43888b5119e236446588dd0706158c0b74871898e15c4438805b033228ac5248523151921c6437886310e20e240b74a9f847622ec54c805b10ad2a761ca857d00c6021497380fd03ae539c020938504d1075e00384af03ae0ae405a4a9b87d20fac1f682ed06ba084c304826b0ca615ec29e92110a0e2a6c24780fd00ee010254dc00b07d2001c1f6857b0a7a141c2478103006e01f254cc8bb0332278a41ac3e907d610b441a86f11bf120d6015802d10692a5e3238df6952b002c00394ce95270084a104a8f87d20fac53f842c951b1aa487c4a8b874a22ca3a3c6710d3a02123a1c1350e861d1a544c67101092a1e176826288e31304354859108e110b654386eb085a10a47b84a879b8a3dac1198f448fbf36046c68d870462109c6c1878f1b111ed626385690fbd11c62b485290fb21ed42384a85884e36c2541c22f04623792540c29f0552395a53fca7d0e96377253ec22f0462381a53ccf5b0c8e3da253bc5bf0b9a147253ad183222e4d5a539c4dd010906b60d690dd256a1ef2538c19b0205239616988e494df01fc8b7808094db0a2c243860894d74cb41524a6989aa138c05743d3883a106c1e9809a94cf169c055936e94cb08a48284a63828204aa018d2b9006129860f381e52a21297e9f0866094bb0c7c1b4903094b3525c0d6806294ab008452a80150f3d0ace159928a94af1ef41db818494ab1e6ca45801b002a362c3238d8494a3377c3238de28f371e6c00f80150c8e3692527c12b0a2a054a422c845003e006c00a8d7e908b21146d3800f1c29211600b80111b0d1ede3cd8df700223b323cdc01f002a36a23bec5cd0f6d1dce3cd87af2255015e12880568e4b06e428481328e2b018c08b92088d270de4178877d0ee60db205ec0bd0e4a211225fc6910f8a13d2152c38b054907fe35584bf0e2903be2cc84d30109035634980ef03fd026e2cf811880db14f4a4d405784460fa421e91ff225a015c02184df298e026c03680d4949711b481e49ed87960f5c15d4003a3da47e421a859f0005272e0c78187071e49da3aad1f7093a1d52479c8f30431101e339832b0cc1000e202840709a6000a226c41d07be04b40a2844c939344bc680432da5160cb41db812a9337266c2139226933736ec79c498b828225f6022803f09c6110a412c187104a06324afc549207d254e11886b287f7460c1fd842d1bf5251e922810491e7023401948eda14e3a523f7c41f25d602e23f1c3bb0fdd1a5e2c686968e0f1f8c1ce858f021e1c1c38f81c291d30bb41a7806291cb459c02c8d2491c71a6c31348e190321f82192c33b042e0c92469c4cf1079233626080a2836f17840db8416917b45fc01585e327fd22ce2ca808f0c2a51a23afcea3011e0e943af44c38986425a44cc029067a14bc09e488b87960f5c16040d585c20352441c6af0d5628f243fc4cf0a5e00a41a180e5228d21d6950915b07cd2196003919a90bf17ec2fb82df10a70d7403143e583ce15cc1f287e0909b0bb42f992708fbf14a41f887de908b0e740e2483d81120b3405f4839821a0cf409e483186be15140a84825875a07823fac1210fdf16a40ee47d58af6136c042405189be01423e9c049232a0e5403f47d18fa21f4c579811315e11f4e086810f174d1f465ac8ad702222d52264c4c90c61028e2c580a28e27163c089871287cf13441f347cf9cee53247c247bd87160eac03147b38c6e18923d3c495053e41ea3cfcdc30c8e372a37ec6e30dfa20ca308c96b140a184450747879346085c4b5462b8c56221a3bcc61f05791d7e3fa81c68ebb212c4c681f7000a257c0588217011a364a3adc03f09c601123acc881004e211a3a5cfb304723d323a4c08d02f51d1e41f803f124e21ec48e8009000a04ac46f80af021a022c6c7406b86ea19fc0aa806b12651d1626c84d50e8720fc01489208e3707dc0fa8db71b5608c46d6471984723be2380c9cd09c6216a37ec02b11191be61188dc88d3307d434c46f18462374c2138dd48dd7371c9e88dc48d331a646e1430186020bc434c46e3804e00b442a46e18b421a0234cc1f70d311afe936842b085a3f6234ccdd1046237ba347c68f13560434481468f821e044447746859e223c5c2168db28c6b22e4464840d118118ae43d821711010d961b2859506d2070ca3386968c1f07d407d83148bff11740fb81f502f20af22ebc22f002641422eac27b003248b2265c4cb0ade02f434888190de11746010910d0411172e01c800500fe066c2ae45c989a602022e1c265123516d6002847708c2136403f458789b613742fb44f9926e24ec2ef892088f701040fa889f111a21ec2f28dcd005620ca237c2e521bd0e060fb838121fa19321c0c5fd03ea21b452189e1127a00ac2f28dcc82eb282420689de813b05d40ef4039813a15ec23d8609000a02749ac857d0af615d401c85c70b76157c004838d0c06056c340805500fe0ebc1ba8155030e16d427c83811182235c45e84510b0e0e0c9fe43818b6a) (ReplayFast.packedGroup 6 0x13dc864800b07d20fb41c890d50a621a041f283af04460624535864f008644c409588350e5e0442298c5770aba16fc24744f787220a2c18a40fb8ca6192c0b0807b07220c4c1ba90bd079e0ebc147868100aa03ec24387690cc503ee070800b07d612fc04981e50a6e301c09580fb153213dc50d8a4913f21aa42ca87b489ef06644638387117d12fe480891111f623dc1c3c52907e213da105c78310321a2a049c90513de28ac50889d7145e07942ca86ab0f6901ee32981610722192c1ac81ad0c0612fc3e283e500f652441c3407b8722024c105807a87cb0ee408f43878c96194c1ac8161072206b430184bf0f8a157c1f583e910f21da4005800707da01ec0f7848f0aaa15fc0c3864f25d2010c08283871062048484f438787d60fa443c807b03de193c021888307da48dc1c383eb07d221e40038051016214c41f289ff1252281c2b5917f23ca1a2a2afc00b000e45ac0c4932f24ee0ebc1dd818487cb130411183e907da01ec0f7855f091e25cc2bf85230b160f94458407b8016001c1e783af07760a3c03d81848abf130400583e9000e0fb40f78063091e0b1c2af85bb0aaa15fc34585a9104a205c32b89b31272042c3b6839f06491f161f483ed0d061a041b9857703de123a25fc64b0ca60d640b08391035a180c0aa800b07da134c26f848709b612fc341868105aa18941b981772192062408f92e9020a17ec02180e110620e1c133810b11ba229c4588a8b118512fe30184db09be134c25e888307220d6432a869f0312024c08f80630bf6010c31482c70cae0e1c29892e901c212fc4d2896d1252217450386318676085c45e44bf844612fc33f87c50b5225cc4b789770c6221223e2ca1710d2289451986318ad607ac23f45a98c2618c454787f7265624d2298c9d713a6273c4b2885713ba162c2908530897f088c25f8931127224b448c88410a46162c298c56b098b184c40a44bf87d20fac2168a8f17de12fc4b9896f109225ec291858b0ad6178c40944bf8c2627144d98a17144a0df41cd833b0ad61e1497943878446278c51e8a0d130224fc3098a8e835b0ba408b949f00c5058632586090c0a137452683ed02c20b542d481ad25f62a220d6c1610c1229341f682d5077616a4302929f035a192c26e83eb0ed2002c1f480070ca60d641c5867f00c618fc17682e305de21e405880430ce2195c0ef8085025e05540b5855f2262038429884c5119e231c45688d91176139c2948387097d131613389e3141a256c49f886f098a00ac472453192a228ac43187c511950b5634186810aee16740c0855c835b05840d6868323461a020d6c161149a001c302864b0ca60d6494f87e3252e06b408b82e3244106b60b0864b0c12181426e92fb0b522a220b0c64b0c12181426e8a4d0ed2002c32983590a6206b40b0838b07520b54474950e8a631374099812d0a8a195c341868107160a942bb863f0c7602142ac85308ed314dc3e885770b2e02120d6c6530c960d643048605149a1da441a81ac8ed30fac1f684dd111e226c341899b0b321da4258863b022d266e00380b5015e0b843de489b89ba0fb41f48577091e002c003929f0b3619fc057855d00ee0612447c0070d021a1c94f838b075e02d405782e100c520d61f58537180e1f4632a8680835b296ca4886090c0a1374325865306b21f44176888f0c8a06b486e861f0d051f4632586090c0a137452683eb07d221e410788350fa1223e304860509ba2a1c176830f0c8a018c35186830d02045c55b48798a82110a41ac043008a538c2a281f28fa329341f4800707da182430284dd0c96194c1ac883108921f442bb848f0aba4dfc4dd83148fa3293400586090c0a1374325865306b21a04343838b075e0c5403181050c7608340cd85308e5f25cc4d68217126104461f583e9007e111c55087d102221cbc4478879113620d40ac899a8e5f0fac1f484470e5e00b421686f11bb5296e34e866294a753144b64a4da9222ae23f2c6471cdd0dee3f28a5b149a023c529411186f62afc089811115691f1602c819889ef15ac27b87c50d1522ce5a48b4d16222cbc59b83a311652ae63048abb0d0215dc32986830716181426e864b06b251745568ab9156d2aee32586090c0a137434e8aa98ce22aa255cc55902ee02142a28104956f13741ba87690a620eac3164ab39fca3dbc8038ed128163e8a3b4c5770b321da2558cb8116fe2e14557c58b09821aac1f24aada18e0c52554c0850072176a298c5310c892a9e34e86808a630f3c1ba413ba60e14c480d813a954b2e8c1998d550bea25a207cc32f0652018a026c04d03ea03e40064aa38852125491e4aa19dee191c7784a9fa7e63adc7a24a9d8092030ca064a9b85be0ec49924a8d85d24c3a4f9c66f28c610f6a2a8660805f096c21e802e9377066c86d49698a36198221ad4ef0643408483142078c8e3a12019c013046610ac28593a30e821e4c190831b0dae1cac3ed80332362081c2f582d322b20dfc97f43d3886a0f4a02ec4050c12017430148b582820102084c6df0f12019c1ff819102111a9641587cd0a2104c6098812f01be077a034c0690d491a1620686848d4b0bb41ae86a490e34374131485990b221c42b5856d168d21c642c8b450ae62f7242cc5690ade15c45a546a5a18e176c0fb826280d301a4329458386e21a0a06cc3eb07da)) (q (ReplayFast.packedGroup 6 0xe4077841f01ee15cc0f380d50d52042c2008a4111c220a2200c90311fa130447a40f789b603dc2ac8375288e0e2c23288790802194a232c5ef0c09035601c86810cba002433186730d060ea40d2812d0a8a100c077841f021628b44898a47141e163c0f286ab0aae0dd4a2383d706ee0e2c1c7895d133a236c2b984c113ca136c2328941068207ec06a8a1d0802518c43c44c18a46103426084f68aaf1aac01c80ef141e15640bb80f7010a236c4f284bd0ae6148c20684f7a8ee1e02262c611101218543098a3e8987280447e8a0f0a460e9a244c4610ab911c625280848807197433986830cc60ea4304838d03de056a1acc56f0ae2235a0b0c8670bbe21aa07dc6af0d5a28e2049c1f503ee10b40498239045e3e72049c1f703ea12fc6fc407b8ca6192c1ac8161072201ec04982e900c6527c1d7868101f6166426b8aa881f7024c329816105d2192c1ac839100c6527c15283ad080603ec1d7816f0c5a5244a7444038ca605841c8864b06b2024c1748063293e0ebc0b785ef0c5a49c207dc65302c20e44325835901260ba4031816f01f611c403d949f075e18045e09105080511c632981610722192c1ac809305d2018c03d949f075e18042f884038bb6493c1e18925124e24ac490894100aa11c20b7c3b902dd03ee0b080930ca60e44325835905d2018c07d86a30c5903ee05982290c96194c1ac81610722024c3008489000a056c20d804300fe183c37e8009025607dc00281f502c2024c30084030ca60e44325835905d2018c0d694910d3e1c6c341836101f612fc372899f021a223225fc6f10dd5122603d85da88ff1f9473b4093a922024a23ec59d075a06040ef44198d0e166c341440f89a603bc05c8680878707940f58a7a864b00b42f192631c05082e37e871a822305dc86a40938c06194c0b083910c960d64338820b0126018c34f86830d020dcc2bb855d0ca6192c1ac81610c0619c410580930722018c34f86830d02165c08842d585b618c2105c47508fa02142ab8aa6812705841e7864b0ce2180c04984890906021434e86830d021564a2340fb9bfa37947038dbd187a367a051cd931bba12746ea409382c20b7447182e705ca0a141e7864b0ce2180c03d865307220d6404986870d064beca2e859b01de195432b848f0aba03dc2ed8aad083212f40aa800501c202c402180a301f6288c4b889d51402218449786130bc6023475440fb800a02c41ac80fb0262183c28081af04ce2864505897f10da28ec290856d0b1613120d7c8d10c6a22e445788c10c26178c80540fb90624a5c43b88f511fa1a3c34240a3800a06e40f282d5030a04cc2c7860f04160e1c05189fd0d0a2742051c52101f5024e0b082dd11c60b9c1728285079e192c338860300f6194c1c883590126028c0dc945d0bb62ab401c80e106ea123c0aa85bf09a6136c20d82d50cb2147432a810b0256183c0d742d5837200140568a2312e227545008861125e184c2f1819381123aa2051c0930c0605841e7807b0ca60e4432583590bb62ab4070837502aa028c13381930caa240c0b588c88327055434082d502ee064a051ca29121e195416a409382c20b9c17282dd0506192c338860300f6194c1c883590a12024c18a80e101ba028c33f869d0cae176c01c87ef010a03b425e84d300860f0c1928a19141625fc4368a37147614842c5856109890c960aa8267081e14842b58325103a207c3e387fb09ea139c51889d922fe24ca207c8ff02d623121e1c00502aa14240dc81e50b1e061c099860f04161aac1c383c30742070c390881926460c9450943c3935e269c2b0847e870f06e4284868f0226221a105c9e1141626d408986848147194c0b083910c960d64141831501c2055417382e505ba0b1c338807b1782180c34082d50aaa15640bb808501de03dc25e80a3266a176c0858193035f06bc1338a0b148e2a2c4bf41af91b622bc54588c08327243c13388a48147064c29081af0786082c1c383a30d2e20a441688190f760c945c98b7917322a44046861501450f0e29081e50b1e044c07d8bcd17522f3c5dd8bd315562f5420686150112178c26141af8a4206bc1c381e50b1e03ec5e78bbb15162f521c3cab1160106be0d7820b07461a5c2c68521105220ac40c87cd0a220c945c9840d17310c962b5868a84172e741338b12835f14840f2858f074203ec0e188b30e3e15b438983c30f01064e0c9858f035e044c1d081c30e461c9c3b7882f0d2e2ec41928bc6835f2ccc1338bd083272c241338b9a81f71aac2b5820a8127064c0b0407b8ca605841c8864b07da0fac1f4807b292203b407d80930a1204440c9c3cf288d059e2e285cd091d04461ac8063054a0ebc33140fb8d0e1a0c2cd855d0b8e15dc301869b05d21912076c87901cf136ca6b409382c201ec04983ad288d024ea4886530c960d640b0807b072203ec27b90c9022206bc301885905d2018c15287bd072e0ebc049913122524a3c021810b0c1a18b4a718491010e03b407384bf02ce29244f3838713f5059e2ca946881db287c4d4890112de24b42ca82170596059a073c0e7114e22ec46e88bf0a52131c1d340e787d20fac07680e70326103c2798bad1c85103e1f48e3f0c8e38ba073c0e71e6a0f963238f2881cf13cc79e840f1e6d024e005864b025620d40498a111196039c44b411186b2) (q (ReplayFast.packedGroup 6 0x3540048133025a195c086867f01fe192a191c90f148627845058a3b12fe0b2e2ef875e81ff16fc01c8009000a07d407f855d17fa061207fc0ff0b9a00e400284730a0d0a8626984d70c0509860fb8005057a0afc17080ae821b035401c8747021907160fb81f5290504360868660837f07dc38d82a10389049e1c3868f10ed043606980d5007200240fb83b5021a0f7419b8673069e0d341a8812d0d3a1a6c04282bd024e06fc2fe41278a3e191409380fb037e011207dc1f703ea098453f80fb0e360a86117871881f707dc5f780fb052a0b2c14b94d505420c8c087890d11d6242c2f08f9305fa43ea191c0fb03ee221444f889d0bc2105c7c9881105fa1e1214bc29f15050a56473810f110109860fb81f5038a0a54087890d11ce0984485429583ee07d444f889d110209862f08f591ef60a7c7a541c583ee07d438d8ee104663bb2093c1f703ea237c43d8917021e049c7718eef053e3b82093c87b123624ec09384f9037f14ec32841279e1a0bfc09d410d81aa0ed401c800903ee0cd4096869d0cae021429f864a81a7035401c80d30d3a04342328084821b035400480d302660ed409683510cae1a6c0868127037e0d1414b90de837f53540fb81f504ca24bc5418dc104663d62093c903076a07dc32b8a27024e25c41d284bd0d5a079400281f5038a018c1308377125e0d2414a86b70f0a1b3c408834506d6288c0df9333064629a44ea436ba9d249c443089d5005620f21a2c5fd09c217e20e2c971038a0a5c49783450646190c2fc432383ee07d411c829d05461d2a11cc1f703ea0c8c11982391cc90d1600280cd01590cfe14e82a31f650c8e0fb81f51cd608bc73c429787ae07dc0fa88e905ca09942c38606838b0f5c4b892eb062e240c0fb800503ea071411488e905d6099443080ad0bee02242108d930e82366a0e2c9710c8206fe4978a2703ee288c2fc85e11c0e0a7c6ed4127897a0c5c0fb800505220afc54d82bd05c20b8c0438a69015e24bc1638861144627542488349024e14b40159187036d05660ac81f7077e39ba0acc1f7053a0a8c7ca414f800a0e72086c0d50012034c09983b5025a0d4434d80fd12e20f7c32b8a270216240c0fa810d029e26fc0ac815717fa23220acd4d5074a07d40ac8993062a0e4c1bb88c906de28a43bb87e082b30e9435681e5068a0de41b787750ee21c9c3bd8297037d053e0fa8a6b0c99043648180d50012034c09983b5025a0d4434d80fd12e20e941ef8657144e07d408689bf0cfe29ac5148a21132615941c1858902b20d140e2410d83ea09b44a792e90c9903f60fb833f0579034e48180d5007203f44df814f0d3a1a7c34d81a513561984191810d112a1514418808505ee07dc002836b29aa3e5406982bd12e20a8c737839d819602b2069c1f71f2a535400280d3067e02b44b882a31cdd0dae481810d112a0e740f28005063613041b580d3067e02b44b894c51cf90dae7df8d0f03ee430415e837712e20dac14c91e8898307dc00284c1057a25c410b829d053e24bc8b18e9089830014069833f12e202b414e83bf853e3a4219fc0d303ee001415f82df14d2010a191c14f01aa1a7c0d289ab0d36240c07e89bf073a07dc0fa83231dfa3b947788f0f053e25c415e843b05be0b84171894f125e21845118279067608c484d432381fa26fc0a780d50d3e069417b89aa863307d41c991390629053e339814f27be264a14ac1f705960b644b887791445053e0a788950ce6289c35683dd079a240c07e89bf073a03540fb8379038e0d3c34d892f057a25c416590fb0bba17842f28a2324e227520e3c6730cc1053e33983510cc103f607e81c7120603541d7867f144205642c48a290aca053c5138673034a26ac34783a1112a0a4c4c9838306720712149c009000a0e2c30784fa829f03f40e3890301aa0ebc33f8a2102b216245148565029e26ac34783a1067e225414981c506ee0e0c1c489930c1e23220e2c6ab03ca07dc348881710461c7c3c281c5058e021c14a84c085271aac0f281f706ae0d6c4c9892f07061a4440b88230e3e1e140e282cb05a2021c4b89331129d053e51486ab075e07940fb9335066a0d3c34d82a5057a0cdc1a8892f132625c444a8383074a0b2c98240fd838e240c06a83af0cfe28840ac81f701fa4d3c4d59335052503f6a6a8009000a19cc0d289ab0d1e0c7c44a8f270a8a44a40c3814f01fa194a0e3c1c71e02191c77e41c7920603541d7867f1442056451483191356071c191415982aa05641ba838f11910c8e1d085890aca070c390872310321dbc34883bf06450c660fb93350cae0a4e152864c838f19fc51083af03ee0e843238ef7063216245148565038e264c1c5837502aa191c39441c794521aac0f281f705f60e0c32686910ce6205c411871f0f0a071c1638293010e130603189ed12e11196004812d080714fc2a2864a88030eac4f6837481ef19bc13240d58cba19cc331803900121a0c34083a9034a042c0968545080603bc20f80d502ee03dc23284c108022784514890f1416148c20686a51481130645288c908ca18d445c8a410a461a920bbc1772a3111962d584648803035401c86810cba002433186730d060ea40d2812d0a8a100c077841f0ae603dc20084658b5a16342c884c313a9100632e86830d02198c1d480090ce6069409685450806) (ReplayFast.packedGroup 6 0xeec97585cd0b7e001415086030c0a136c26f843b0bf6010c05881af25064a5c098815502a603841338a3b10da27844da82d512fd02de01580b709b6180a05bc2a1016d0356421802910f902de01581c1004e0eec34d802b01aa0014058928302aa009c1dd869b00560354330867303ee07d405b804301ee19bc13140f780860b9430240d58876181205bc6610ce6009c1dd85cd0b7e07dc00281f501624a5c098815301c203dc280402b8d36009c1dd85cd0b7e001426b84dd09ca13840b580b12506055494b8641080e018c05b8661026203ec0ac8153033a00ac497883f124a249c49088a9127a148c0f5835901a900ae002802709ca135c1dd869b02d602c49418641252e101c08b800900c602dc33080fb0b9a16fc0988153033a06342a484dd00fe0ddc0aa84e1080a11840df83910c7a00aa05bc3bb0cae05c2015c407000a02c497585cd0b7e04c40a980e1016e03f401589b701fe261a015c2d703d607dc0fa802b012610b437887df181638046f2875d060251e20dfc4dd0c1105c626e80630c120e44326416b83ee0b8c15e414f877607dc00283dd06560af40589296821f07dc0fa810e824f05ac343410f86b60436020826481fb213c425885106f203f207fc0fd016f22dc05b89b481fb0e640b882f10ece1dc41b640e9934628144de898d0d5e0e6434940d58b1607fa069c31d25fd02de3f085730b5d009e074867301fe043497580d301aa1a7c34d8657024e0a5401380b70193134c30140b783ee098414980c911fa25ac50286af059e02dc42d80891cae395414f8e60816f268c4b5839f03ca07d405b82eb0e02089c0318523004600dc1bb889110720cf48a440c984c20a4c25e81f501fa023427182eb044e21c40318023006e17741bb810f011e25844b188810a4603243868838821f23bc473890b10ee0e7c167861303d20cf484e408d86f6239c046883a81fb07dc0028e5b1caa39842068495150239744b184db08c1009e08692eb01fe03a406a869f0d36195c093829501a607dc00281f5004e03f40a781c30086135426d843f0596118408781bf06460cfc1bd8e530462397a1bdc08f0116211a19fcef5092e3952191c1f710b625ac3c380891ca9070e07f80e9021a4bac06a869b0cae049c34f82950383137c30141bf83ee07d47798ee704623c5a013c831004e138c26f84d90bf610140df89210d0a249a013c1f7000a070453484d509b60afc23082cb06460cfc0e180270eb2216c3098866838707dc6d68db3038636d219fc1f70c560dec72a432383ee07d477d8eef045e36e2165c1f7057e237c41f8937124e245c309808b1cc107062fd820b10f620fc49081c10052134c6db8db3080a2a1214ac1f7000a135c26e84e509c2098423080fb106205640e086fd1b5a36cc6da8db9038712543c341c18e8621ea0acc67303ee07d40e140fb89ca19cc0fb81f501f645b4543412781aa03a432b869b0d3e19cc07f810d25d6034c0fb81f5024e20c401180fd029e056401e80370382070e2f88a868383070447388f51076242c29181c311fa184c206808d1d3d070e35782cd03d612f400481f7000a134c16288f925ca19fc48788f10ade0df4348881f10421b3c3fd86d1017e132428684b4838312f40f2858f022625844d8899f109e1abc291808911a61bbc36787b90fb207044d184d3134215bc4da41c18c2623320acc14f004612f40e080fb021e044c4b089b102b2010c4cf84d90a46178c4d180c922463a8a0acc1f7000a07d427184d509b6213c4d184610112184c43a817b046239b2087c1f7000a23bc4738217021e138c26a84db107623f42308748821f242ca6a81f711ea17ec2f1833f1cf103ee27284e1008503a607f810d25d6034c06a81f701d2056434f869b0cc20afc0d2834f066e0d341a88345052a1d6c0e1810f0a4e237c07d84d709ca138447e86fd107623d4206808d1b35070e3ad834503ee21ec44f852501f6135c26e84e509c2224420286fd08f6223420686f11bf9056607f810d02b203520e0c91d0226237a074c0ff021a0354074815985260ee416540e983ee070c0e080ff021a034c06a869f0d3619840d2834f066e0d341a883450eb606fc46f887b123e246c48b80e929aa2a0478240e983ee07d40ac826d06d21c1c17f80e91dc24f9472941c181fe043406a83af0646070433081a5069e0d441a2893b0eb606fa191c10d01aa0ebc07f8293059747140fb82bd266a1982149c005015a136405a41c183ee07040e1d1c5057d0706069852503821614086800501aa19fc97283af01fe4bac25e81f703860a4c26984db09ba161c31483230aca198499a81a5069e0a9419b83510eb603ec43d84f9226d0a4e29286ad0b0a27dc47c89670aca079434d83a5058a441c04789e88387034c29286ad0382043400280d50cfe4b941d780ff25d6158c34d8661058a06941a78351068a1d6c0df88df124e164c48b41c181aa19fc1d7810d097a034c0048005120e28d451b81e50b1e1ab4292829313e215bc2dc87d70da6435c89d899507160dd40aa81870386070418c83a50742021c1a6901912c10a4e06980d50cfe241c2c78a35021a0ebc26984db09ba0b2c8e2826081ff03540048133025a0ed41a8865701fe0a4a1b7c5250a46277a165c9071406276451882cb12e90dae0d788a885271a1c149864c81ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c0988969039237f43f68d9e821b039c020802b004e06e428481f703ea17dc0b986fd01461a6409d8ddb1bca3734116827b036e04348bf811d0ff2227c86b9332821b07dc6ed802b133e252410b810d0d3606044b1411d8a5e45fc08e87ff109e1c2c18f813c836f07dc6ed802b1362255410b810d0d3625e40c0c3bb08750476297917f0ffe1bdc38583e7027a0a7408e417383ee01040fa85f704ca2474490887b107e13e449b8029222a376c6f787ff063e1c2c44c413b83ee07d409d41718caa1a0a073c0270b4600e429a80e7010905b64508d1d10e500ae01385a3007207dc002812924aa0ecc99a802b01c614d404283bd09c60af4058402b804e04a40fb83b3066a0d342d180390cb249540158085005b1474251841a805714cc3284027807200ac0b680850ce247140c08027005905ae0048375071e0e2c0814027804e05c40b6802b0072021400481730cc207041dd87f50072021427e8546805b0604016802702e205b40158039010a00240b99112814307dc0fa90df04ca0bb42fb402d804e06041dd817102d605b40158039010a06dc00481730cc21fd4085851f03ee07d4325853b014226644428987069600b409e870b101e19ac2ee85e5038a170a016c023005a00a448d884b05d6437a050c02b007205b4042853b004e0eec0b8816b036e00240b986610fea4a0c085851f03ea0c54535845d0bfe0ddc1c980a1008a17f40e381e703d6277c49d8325147107ae334880710321a344f08a3b064a24f20f3c89f11022234439887b113a22240f384cd0736200a050c1f703ea098c86f85dd0046010405081ed0cce07ac4039327114107b65138a0913be23545578a4283d7199c1a5941c82e70eec2a2865702e505c60b68027036e0724015817103d612e401c80850ce247120f5c02b007205b4042841d252a150432541b7805600e40b680850ce206da0f2c87310fa016441941b782d607dc21e865c835f07ac0f4883282e300ac01c816d010a19c40b84175800a0b9c16e80b082e307dc0138171039e05ac0e483350cc105c6015803902da02140138181252e05d4090817082eb009c0c0929727e20554015803902da021428f816b001207dc0fa812f0d36195c15f81af036e071c2ee817501c20c5453592e906ee0e4c03d860903da059c02a81e50cce201c40c87570d1a25644bf89c7059209b413e41e59486347446a41c7805600e40b680850c8a11740e1c4fd00f505d6015816d0302009c94b810b03ee0024097869b0cae0afc20f8039010a0f1c0e18a27038e151c0ba84fd1daa12d472741c7805605b401c80850a7601ea0e1c02b007205b4042851f0cce19b4402889511221f2c2c58511081a22340e0c53b0c9506fe15482a329a906de004802703024a5c097816b035e4fc4015816d00f6195c01c8085000a07d429d81ed09fa17dc18c845d25d207148e3915e835f06040138009252e04bc32b864c834b0bbca744181805600e40b693ed010905c60048403025d05b6013859d01e905ae33981c7069a19320acc4ab27e104ee6c1920f1b0100ae0ac813b0c82001426e84d708c200ac2df803902c31a0c34081170ab9056601586730cb9053e53f81311e9a08cc7bd413b804e00ac302810d8d061a041d68181288d033624b923c817f08c405bc27b0869028e0518a390bc6277a051c5e10bca276a015d2eb004e00e40fb800507761a6c01580b70cae028c09d87e325061fd40858407019a17e43ad80bf0922043405882bd08760f5c0da81b30102038426d8477029e24ec43d84f90cd9053e0fb81f50dfa04c40a784951baa37f41188dc6829f07dc0fa8e010df2375a098c1f703ea373c53e8ddc821b00e406381b507261932066c1f703ea2a6c06684e305d644d2066c1f7000a07d405884d50bee043205fc14f010e12f400285f90eb6033409880b1017e24ec41f89370e8a0b6c8a24131807207dc15e80ab07ae04c407081b2817f021c97584bd03ee00140fa80b109a6135420286e3017e21ac433885502c20b642168159101903360fa80c7019a02a41824159810e12f40fb80050162135437180bf10aa211c0b082971bb502fe1a382d7017e45143798a270e120dbc09e414f83ee07d444a889f113a224429284d509b202ac2fb80411066220413282db10f611ec37e834914fe0a5c0db413b814603dc01341319412224450289270692178409d40a3816e195c01580a30b0e0d142fb843f069e11bc30340a38056028c2418602824f22ac4a180e510f9028e09380b700561a6c01383bb25d607dc0fa80a309aa136c223814f034a04843ad826305ca181a051c0b70cae1934015860503ee07d409380b7004e0eec1a681a502420104132865700561a6c975800508764ba407082a101620dac94181550a02099c37e8381141625fc051829714fd049e01581c081d3216c0f580e881ff0b1450289b11386265c178928081fb10a41178fa481f7191c70140b78cc219cc34d8027077602dc07b928301f603f4a8c868681fb16fc01c800501fa137c26c848881fb16fc01c81f7000a03f404081b507ae0af42ae84a1016103f62df803903ee001426980b1057a0f5c0da84770ab903ee01380f725061a6c1dd85bf0072001421d839500c60b9ca2381b30162128434390d50b96056a07bc16d024d02de330802b0d36009c05b82290ce6) (ReplayFast.packedGroup 6 0x1684312402b89ae18b2014c59f010a144c258400981ee3a62002c027007200ac002853509c600a2002c009005600140688027007204c402c402982620212002c005005205bc21d4029800a00ac04682b90012031c01380290c3e07bc34086730586192a014c009005601e43014005801200ac03c840505ce09d401480270a1207dc0fa80050892035c06480e70bf6136420d8629011e258c4bc8917085a178c04980fd00d5023e0df80d3124e023c46f40058052009c01c8005052602d42cf8058819301e4202807505ce09d40fb81f50892035c26c85b5083618a407280d512c625ac0bd80e7122e17ec0648233097d039e0fb81f504ca11bc33985f681ab106c0fb80d501ce03a42148e7101ef0a7c73f40e983ee39cc14f8e8081cf276c30989cc81cb36847368e7b1d323a7c117904f228646da06ac1f71b2a0a7c6c9402b804e035401540a387624e02046c1f7011902263238f7880d707dc0fa80c91bca37346ed8df900424f9202dc0af095e11c2015c00900aa00a401c81f7000a04c4042802b09ba4e4c26b84e100fe02bc1ca86390c7a0afc05180e7079a043c02d928f01ca0f0c49e89251276248449380890d5614b403540e583ee001405782bf03ea034c0728239019236441188d928113237c41f8917127a249448f82cd01120df426540e78056002400280390262021426e807f072a028c0f7869f001207bc34183a90cbd028e01c8131010a001426e84d708c2009c339865500f606b49588680805704c4015800880b71a040bb8682805707cc3014009805200e40fb800501ce1804098800900b600ac04282a1015e18a4046c16f2661016e01581268013039c05180270012016c0289363024d016e00480e7014604c401480270072001402d84d3011a116c3408687075e10ec05680e8801313fc86480090d0d016e0fb8005005202bc15f80e701461804013805b00f6195432480090d01028e01385350219016e051805a81d3134c07b40a3808617e400280ad01ca028c48b89370c26249a046c119091d002601381f501ce04c4004813b0152196c32a8029072a193c00282dd015a43540aa82e5058e1804088855b0306499402d80430bf20014056841b01d203fc0468613122e028e05180c88277039c34081110d0504c6013811d8b2e1b82004c02b023a039c08681270262010c30085fb005200e400481f7000a021424182a108ea02bc15f813b0b020f3c1ee944702a605540c380e10cfe13140698500827700a400480050d0e0614298413183ea039c300802703ee0d6c27f82e50d06098c32a85f6824f039c01c82e709be1604093411d80560472093c41901090476073810d0052009c01c80090c9a103c32c8655083604ac6038680821b009c01c84db03061b8404240e783ea009c30182e902b6160405483cb0d0e1a0c08680e709ca0b0c03d410d8c3e10ea073c6830d0e106401480270072001405680e708c20a8430e80f787ea0212073c029000a00240c28027256201ea072c08d037e25aa069c1f703ea053a064c2391b3d016e2fd804303ee07d402d80a314fe3dea02dc5fb000a02b446f883f122e13e40c9405981aa0212014c029004e168c01c802b010a137c016c4e50c0500ae06a80268053009c2d1803901ce00a40918539010a00b402c80270052048c01592970cbd016601380290246195469580270b461f8ca128682805300a402c807b072600e408080f703650166014802701ee19340b88039075a05ac9bd4029804e168c0048005005201fc02c81030ca6009c01c8533010a12149ce4059800a00a403f80270b46016c02c864b0a6607ca02dc0270b4600e421c8687090e021416185370c9500a601480270b46034c02d83cf05d2077c0ba80c901ab14cc03d40c98072032404240d3804e168c050c027007201ec30486050a6629ca02dc02900b6160434180270caa193202dc1f5004e168c01c8005072248d414783cf05ba117417481df00f61a1c30180b109fa03ba014c02900b3009c32a8d2a8053055407380410056176400481f703ea043408e805b0142099417683d506aa1774927810301aa00a44ef888d133e22e442a898700b2039409e813b1c1d00a601580e702aa043408e805b008202841aa81f703ea09942ee85d905da0f5492780d50052227c43588d502622664169887e805300ac073804102aa043408e805b01420cdc1aa81f703ea09942ee85d905da0f5492780d5024e002408180d3005207940b6402983ee07d401488371096039409e813b29aa383c13d8eac827b07d47098eb104f63aea093c887109e22dc4c280e50ff9034e0b9813d0a5a1ab40d78127106621cc26780d282e707dc0fa94d51b7e09ec6c1413d83ea370c6ef827b1b09049e18f941e81ab0024081804103ee25144ab8949024e21f406a8da31b4a04ee18f866c80b701040d7893b123a248443d883f11521ab41a58029099e034c02d891481a707dc1c282d300b203046c180d31b09016e300893d124a15bc1c487e100b64c7208ec10d01ce010411486fd0bfa04ec08e81310bca22e442a805b00b208ec3008948826321ac46a805b00b227d43008956823b039c02082290bfa1bf409d810d0c5e00ac0fa8de51b9a09ec08e884f116e251402d8601134104760738041045217f437e81f71bb61a6401580270a120c7c10b865f0d36)) (q (ReplayFast.packedGroup 6 0x107e009822f2885082600c827b083e0822266c021003238aa204c4950811132e282807a80bb122c02e44c9a26601ea212c6810a92017a191c021092a48f48438461206a2eb43608425084616141f88983064503ae21493bd01d61e4a25cc46d08c1112e24a801d0813421c2768bac87cb09d483143a588da09ec15540ff8a0a337c204842108ce1aea035c3ad00d501c666f850501b600141d2840909b6112c2e2814501fe251c0d38070874718dc30241d984f641a2035c3a307ca01ac0ec80210972047403d9385288e131627884c3a806182225cc4b926f2047225cc11d0972511c1ba86090c0a0f5c8e844c1834e01f2035c06b0745092e156824a87473cd40ec8f2109723cf401083a302da3cdc21380cd1cc6525c25fc11d06ea511c1c5860503ee1934317878b0cca179a25cc66f023a19349bc90f0881f125499c41d98972076420744b983b23c92256c73920521a6c10d8219062e0a4484f91850c5912ae06d80048947125422e90b083b30eb40ec4405804213cc363921309da1e7420244618d8e504a21cc49129e5076621c81d907c90dde27490d883b3118421c806b02da01ec27880210746191c7958f3108a207641188f330a124d341bb44a1853e50da230c43908c201aa002c005216d123e00290ec80df00140374489800a52d2243c00517f112160029032890700148dc447b800a453223bc005231111d6002912088e700143d14471800a42e2237c00523390036002800c88cb01ec34092b128c5118601083a3000a1f9c3238f2b0cde01ec15284f10842349c88d84950a124714799445d853e125421b443988723cd422e8f2088bf08c413e445d9e7a3cbc118802104fb41f481c873f04f9116e14888e288a31254a79432186424d6a224c46d088b006c926443d8d3618dc3d9932109220a440bad23b0e9a1ea4139817508b110e61d18f3508723c8221dc2fb259110e60b684391e6d0e6618b839888730084337807b054a13c4964842105f6349c6ad849504524cec79f44378fd65202219c467225910b681085c0877f08bc1df441fa0ce418a20ec2750837521497790f4882f07ec138440f8c8e3c8a203c46d27cd101622884148807119c40043f9884252f21fac46d26510f9e095927d025d0f8e097822926a90f1e13a90f48787075405643bf8d8653ba1d6c00523010e9600283e9028246e406d8505081245a4083839300e10bae2829490813310dc45a91e301320bac1a782628133001485c913d14c6145c04c43a39e76191c796439f97be01ea1cec4291a290e66814873908264b4410d40a78a361b540b580a707bd0e2680f849523190e1e19994b0854b001485d866f2622047496485fd0c7e0a941c583550cbe1a7c03143838a124d5a048c005012108ce24882328703007c9c4437d8a1219948f5935686f70dec20984e909da488c1fc437b8f261e5c3c487ab07f213ac22b43778436109c8c941b5a67e0102038c57f00e206d21b7c35b150d0db6010842701990dae74e836b2022125c805436b893a126480243598c8e3a6a1a5c1d1015d0d2683a821a825b125c2a49086813b027409643458916202a19fd2b10aea4314099433d9bb2380c1188dca866f135405c4325864a0aa41518f82864b39d414f8e8286471bec079431d83721bb218cc4db08850c1691c9041203d0c06285904485e3006c00f8e1885d30084a264233a856469411942e5800a42ea170c2af24c2018a16cc021002a372a16bcfb51d0e0a747c54233846617aa16ac1931f6908f6009823c85a70bfca0742438482090c031423f8482090c11f82cf861e018a166c27b0e6a1b248d042cb81861f4a161c2e510a50a86a088f5e852f18ec313429389220a4a14ac50914bd02660a088b5008a0bac04c8263079a0d54365810285270a4425d428f83761c1213ec2f30435099e2848bae84c300142ed424f88da5104943423d84f640da11dc27b04e108e61d5888b06e907761c590bc8247168c09181dc844f14a42908af884470fac28e4037806e04aa105c04b1a96053c0e4920883ff14d428e41f78ca61824278934a83eb449487a84912155071e1e781c683db0f6411141eb809652ea048c3ed0121079e14e905083cb01f403f827508bd077e24c82a320f5071e175940c838b004c00c8d84838314e468841bf86b64ada0dbc2a3284506be118801d28a106b63d493188327191c7e241818aaa02120bec27b243105ee3238ff882ef191c766417586c2152498b4173a40e1beca6f400982e600247384173a9960a741518f9e82e313c403d416d800a1f9a0b5c51b0daa0f7c0a085a70139056e2cf924882a70b741709398829f0ab407c8a58827b0ccc099413b8cde4c3c2fe84e10889026e97084370276026c20d413ba66e10ca098c30b22f1049e1e78a56823b1b6c03d411989fa470a088c015270d043e1729104821b006c93d40ff81b608f207ec0dd14e101361f6804c81b3169c06c40698be201a207bc0df07c503be1d1869681d313540be40e7895a106a072c57701dd035629d87d481a700549d540c98cc2168432f40b589160a2c30440a186d20be2049c24f0cfa17e201dc4e30076521a018c01f026e00c2047c6471f690236331865f273629dc2d18537010901e63238f8a80d7191c78f40278b3e16843164005804e047400280a080b30da484240398b3e) (ReplayFast.packedGroup 6 0x1ae417e816d1f82125c95480cd0a1210847e28bc91dfe108c6f0841f08a708bc2564423a3c648a489e42fd85ca019404b819f0d8e1e442368c7524260bf41b6cd1f0a521b1c3d884972552108c229858509ce15842a88d2321310bf604b82d78c8e05b47e5419f8c8e3f3a0cac1951c220b9470b829d0d8e42149f287b106c209d41b64195a986067a033c27b08da53648358067175631d42b082fd032a14a438e84f4833f067c04b416ba55a063a04bc2e500ca01ac04b83ad05ad03060cd804b053a125c060854902d6341218ec69b01190b5e00e8019004208547438fdb1c5e3b04025819b08e23f6424b8fb505ae03042a4818d02d7061c1b0831c828b1a6c4139316812f05140b580971d1a05b42c58e888733182430284670c5e45ea1b6c687215e182204bc16b012e152c34d83ad02da1a0c1b0836d053a0e621b6cfb506da3eda04bc16b028a3ef414e80970d3605b43408fe70d06152424b86b4812f025c7fa454ba98a50da2a2c27b07c105ae0a282e502d50cc61d68fb482eb125c31b829d02e905161728331028a14b631b869b28c61a0498881830c05148e03d90e90c0505160a2816d058a4a041308e91042a0afc73e829f12d905160a2840b058a125c10a8261057e294a0a2c14509b513e631792f8828b05b494081451fd1136e0b68fb68747012c238433185ca3a2c26d82e500ca01ac7f584f90c6e0e8c1988f0a874752dc5e443319f720a7410a863707460c5c8f7873f221609841f48fdb11c60cc487b933108350e8e31b821507461a6c98b866325a6155428480e30922521411483c089ff134c25943a386e60dc413083a3266215bc99091250d424a6a27ccfb903ce3fba270c29f0439136e172833982da3f8a0fec64703f90a9e22f86471d490a660b68fe4840b08c42a7907d0d7a40e484387330e7e1fa438782050d8a086c530837f054e0a6430983390bd217ac356852d0d9913463238ea082d705ac74544cf892a4c621edc4f91d290f1e9e68e9a80cb5174032415f9bd23f640af8ec2874f02547fe4139885204e21ccd02f0d890bae83693bc848b08bc13e402b8d3600ac471422d884218ca115c46d26d505ae35c87390b01025e24c814480cb025c010806502d607f61d68e9482d7191c0b541bd8b3e088a0b5c065012e00841d68e8682bb19bca318bd90cbd0196032809700260074010815d02d6378c6d48df7053a0da4139874d0e721b141758e0282d70b9404b801d00ca057401083ad02aa08547fe8fc5241a3b341b48a5d048a09cc78983170e9a05ac531907111da52fa0d6c73f0ea643840fe826e82bb019404b83ad099d030624b829d02b90196172809701820eb432380211fb6125c2a780651fc206f42c481ac837b1a6c7ed90450a12518a0aec3e108b207f43d4873921c1030604b816d00420eb426d40958c8e3f6a032c6470a9e004c00c80650552126437387a9037606f483887390fd602541ed90610c2e1344116822b01824c04377409785ca0f1c1cc80971d423a3435c815d1d4e12b41188ea5087a3a120aec6b90e721b1c3ce8c6918da1254230901f247a421c2918421098e15342a5850f27ba1b74a448ea4812f0f1c172839909c2125c0ae83a7012d138e18b821d0522238c31684d7096616649bb40978d723f5427f8096874f138424b815d25521424a568097819a4aa429186b920e21b1c3f984971fae509ca0b82a9012e186c263854b074d057614e90870a8a057484244e189c21ae42b8900f0afe5224256441d845210721ccc3c705ca0e642b584e30b171ae432384091d1e13fc74844e38ad6191c2048e7d087a3a421ccc3c707324ee427145899fc213fc7ef44e38d720b9427186470b0f3fb427f8fee89c71ae4838849d05524fd4a29947f175a025c2718f1a8b033fb4a1e8fb887330b941e393b9073115fe210923d21b2124428492d30bde47121ccc6b90cde15c42bf869b238a197c28483988aff191c7f74571a0fa1fc435c849d055251fc5d6923b062e142431786190cc5138e18b87248993125c98c43c789920f1c0b68e9a89930f1c26444e1a01a13847e744c982da3f2c14e80591fc90f1e1e3816d27990f1e17283c702da138a1e3c16d075a1b1c3d880010f1241f439984c90a9e01942b886c70f620a7422b845927ca016423383c725091326000878902aa3fdc264857388420a922b8cfc11f9a15c431b8229185e413a2b8cfc11f9a521421084c8867b0854117833c8adf521416194a882130424000456d88da416a053c0a708e115ae3238e8a8acb191c762442f8d62254c21744fb88da13ea2b1c6471c85157e23681712651155e7f28ec3074311b427993288693006c9c741e7893a051614f93e50a8a1b1c0f386b928a651fc13c83a10fe608b483892f921360252095c0dd028a03dc0958509062e0d222a3c27b275a3f822a2c29d0dd115063a990628a7305c48f045379c3e005c7574535888214ce0a58d108a6304e476341af835e3f52293d3530bd9149613a91b32979148601093f68a3f12b435c451780423ed2289c29f0ba914463238eba8a1b120c7864501804208bc9de842911e50426084903489ff08c4256410985f6042227dc171242513e63238e86883f37847e3841f1cfd13de3238fb689cb191c71844e38c8e3f9c7448fb709c308c40f344db8c8e3f62267c0211fb9))) (q (q (ReplayFast.packedGroup 6 0x191c02a8fd928c20a92288c46d0c8e4f4c236827b1d8651848da85411d9511ae047846d0a2213cc5d5878d0f56191c7db914b255511a6032800305ca067c234846b0a263b5c7228feb091e030c17f92c902ba3c64294c31f27d608a401f835727650576337804f042a072443280ad09220a440bc92a302ba1a6c15e451385ca02541728003033e0194234846b0aca10ec32384f31c66123c06180f108424e9c6938f0b09222192078cd11297a04d411480f10e621aca282d0350f42484a235c43b281d11a6234846b2006122472244a99c6612247f1446b89521224a1c4469833e503c289846905fe3f8ca308fee88d33b3ca308ed8833f067c7dc410984f60422217c46d2416118421094851fad10161e98e4c813713cc202809a835b38b42448fca832f3b442448e1881e71b1c3609035242641f43c886fb04f211ac23487331a2a03c4079852f032e1c5c2174003835a000c172806b00ca004c00e80190a5214142378d8a8a0b0fa48ff84850a0a38622a3c4851c8514a600c80211c7e3ff47e284891ff23f742948545887a4002294d01d08ba1d320d6c3ad0359114e262807a884748e468483050f521084284873908450bae24a82eb29dd10760248482835b000c172806b035a3f1427a8fdc835b0b940358003035a114c20e452581864f2468843f984520fe227ad07d0eca1d4c02c827d27ae085c0fd80a088a7114c251d07d0ea6047403d836109e209c4232c4032425114e2068fd7092a15cc91e441d9ffa3f3c7f5907d0ea6407420dd00f081b18dc1b643d38d8e1e4481a841d20710db603d84f12806180a0d6c16d00063fe400182e500d606b47f242a59f6a151c71741e786da38b20d6cfcb035a402434d8464835b40743a9910b00f65124152415f9fe638d414f846d04f6174a060c16d2005000e32380650006006400e80c102be11bc0e2415f87d247fc24285051c2503061728003003a019400c80210026079c060815f035a0084172806b0a9e128c0f2c43d1fc103061e984891c5d000e172806b035a019400183ad0d7207941988fef0182114c6f540c183ca0cc47f780c120fa1ccc35c840b067238cc29a80c326ee1a6c256866f28c608a432f8c07024a00fa19cc05504f6463c11494850c6e148a198c29f210a0aa61b0811c83cb41f43a986c70f62153c843935f099e0a9c248846706623f82060c6c70f223b147ed84f30ae60ff2001c2e500d606b403282a903ca0fbc00180c083cb0b9403581ad06721034172806500d606b419c81e509ea12241df8e39047a37c21dfc54f077e379c20d8d8489eb3fa41df8de883cb06b4172806500d60aa419c816d035a0b94035854f00ca3f647f4841b1c620124061811d00f60d840f2810125910aa61d682a9067111de0b68fd88553103415484771bce0efc7f044778a9e11dc7658df109e6334c201903e88ef0efc20fc16d1bd10aa62a782a91fb23f849558489053e12442a28e2e8553153c20f82a908da106c81f84f31d95107e2448ec309e60a7681f846705390aa67098e3109e60aa220dc27b29b24124831440d8a9e41f4843905b0ea612442338330854f153c1534331a24a46ac87a42a9a6a214243e042a78136416c1f88376853b0124061848522ee29bc03f857d142906be12e8a8c835b01940d68021003206ba0f3cfdb08de38ca0d7cfb508de38a20d6c2e500d63ee4198854f00f605b4278809b1f6d03061d68fd881371b1c84387c30f2213bc2068d14812f14948ca4065a8ba0192041c50b25510196172806500d6025c041809b018211dc01082a88183026c0418019012e191c705409b81060b94032806b0182079c04d8477003238b40d68e448137079c060808305ca0194035847700260064721809b1b150306041801d00420b94032806b03ce0a7406081ae853b079c1538082835b0a743b981ac81830e8c76680c11ff90e8e00c80211c7d0a9e0108fc4835f079c041801900420b94032806b1ff20fac2478e3e81070eb41d181af05ca025c04184d1054e191c2058215087a098415f8ea7058a0a7c24a896c80cf0b4c32386c720fa00043d887910e661b7c03343a381060e8c0f38e948747079c172806500d6020c1d1804b08e23a6a1d1c1e705ca025c04184d11d36382c1b6c46d243506be04181ae8553191c74a41af83ce3a12041c4f501050656205860d093a0afc162896c81070aa4172806500d6065404b83a3033e191c0d7907d0e66191c025836d05f63af40cd8c4d09e2484c233808304ea413c1188fd48747065404b82e500ca01ac20d907d0d8e1ccc3ce841f27de191c11483a31f9631ec280c4212579107e00086d70d8e1e7483e873f042a191c1b682fb083e206c28085091d7a378c07e8141029227ca1b6c6c70f3a40d413a841f18f63af4638846706da484a20fc04b08e23f2a20dc2e503ce3f3a0cac09709ce025c20f819509f60aa67e281e78c8e025a0cac097032a0bfc17282a929861b1c83e8e3d0f221ccc4a9906b0d66391c13a8229083605b472481e71c810aa617f907d05521ccc7e189531fa10aa67e186c70f2241f439982ff042a41ac35982750452106c7e982bf04c20aa40b68fc9058a12744b64195832a13d604b84e7853a421417b947c832b025c0ca841f8c8e38b217ec471200d065617e8194821311b408442fd85ca025c0cf907d0e7e) (ReplayFast.packedGroup 6 0x9ec25440eb82ba3ee205fc4f301c201ac2a7829c814f000c03280a71fbe3ed47ec8f0709124d0c71780bf1fc1029e075800300ca0b9410a813902ba029c011822f04ca03c4244824f1c36146c9a192eb1c7211341df81c900d503c611780231fce3c2435f844702ee248c20e8e30814f01940ae800301e212240bd8231049e386c6c2851b04e2029a0bdc3eb0a1a37bc786804f014d03c6032815d00060b947f38f091bd205040bb80f11c6201242418d11253a108494c855d0d0204741d784be82ef08c4236827b280e1dac190873306c23fa43d791dd262d057677e8fb717461b5424484210922292c71441399d923b0c75d8eab0daa4d0c2488ecb053e0c8413a839881e3013c7848de91c6205040e4819b0672344407b8183030d03ae09c806505ca3b1407580f100d503ae02780ea81e305547858fe3014e37aa075c4711fc5026e1728fda800751740014097853e12541e04003812e000c032804f0009025e04b8021002603ac54b80f101d6025c00c802100ca000c02782e5001a05740bb817b1ffa38fc0cd853501860ce40cf90db08ce09d4155809b200105ee32380ea82ef0194001809701d6013c238802102f50576010819281e303ac04b801d004205da075c097002600846f380970a420064010851705ca01940018fdb009e11c47ec800d1c5e066c29a80c30672067c86d846704ea0aac7f0809b835a1a6c1119462812f000c1728097013603ac1228a9702aa0574078840b0c8e378c0338d8b04fa08a495e813b0a76150c9ca40f18c8e03c20aec6471bfd03ae04b80eb05ca379c7ed815d1f6904ae0e481eb02560d84148902f043107de05b92871fc212b4396415d99a61b1c2eb82750f620a4414f81f51fc103ae04b806505ca03ac0ae8ded1f763fac11782eb074d05766f6822f1fd63eec7f28489049e38d2075c15d01d5079e214800121b213a43c4839c8257066c0cf804f039212ec05681870922031c2aa812b010906be233927882bb1ac40008cd305f61e2413a81f6827301941728fb91fc6122411e8e3281d7042420f8ddf081210f46f8409b812e000c0aa809b01d6057476681391bed0576172815d048a37fc6028da905fe0c8c2068e0482bb0914078413985fe1ac2078c16d1bf503ae04d80971fba0a646f684290a61026e3238097013611dc6f3822f1f6a175c35c829f095a3f8204dc09701e204e4323809b02ba08bc75d84f301d60e7424a878b095a3efa04dc09b1b4904e632382e51d8a04e4084c2e51bd503c604b864702da3b0c2798de908ca334a04bc0650006013c2388109012e3fe407881e705a9025e3238096835b013c116409781e20194001809702120b5402784711fb206b4717819b0a6a030c19c819f1376119c13a82ab1fc21a6c0d7422d839245a42bd805a835f013c2388fd9035e079628e9462835b04240d680f0821303c40328003012e08b408483a507a60792169c509062e0b4a1e9c15500ce1ae422e83d3087a39320f2c3a5012e0194001804f08e207941e98e42874b191c084c22d01e20194001809702120e9471a83d3833614d419c819f03e50e960328003009e11c47f283a5074f10f47f9410981e208b408480968673013c0cd943485a7125414f91868213000c032810902be10240278339087a38e20d7d07d0e7e07240d7922914c504260328003009e11c408483391c6108b607880650006025c116804f08e23f2c1698e2d0673066c29a80c3033e07cc03f42d388da10bc35c8461045212b47eb422d8c8e08b2152c027044509c60a080f6845b0194001804f012e11c410a81e51c52066c29a80c3033e26ec03f827508ce14940a081490a3a27ca0f2c4fb01e30b9407883a6833f013c2ac81d1030d03c60328003009e025c17280f1033e191c0f28e450336030c4dd807f04ea119c29281411e320c7c88782290c024c3a0f2c27b20fa1d4c831841a835f07248f1822d07bd067e0278471042a067c719819b0a6a030c4dd807f04ea119c2928141029206bc4f98117180e34120cfc27b20fa1ccc3a9833920c63fba078c2e5033d025e234809701e20b540f281e78d7211742a241e588d2025c07882d50c8e1ae422e81e481e3000c234809703ce01940aa80f102ba09c436386b904fa1e4411482a505fe40d413a82d3297a4bbc8ca42d398660c8c20242a588ba19bc99d8edc84e3057435c845d1fe610ec1e9415d8c8e102404d843d1d9503c60018469012e079c03280f11c5a3af47dd848f01860bfc964815d0a523c02078c647000611a404b81e700ca38a475d848f018613cc96482fb02ba03c477e8421274d079e0f3827109f63f141698ecc84e301541728fdd1f760e947f9863700f6148c2fb86030cf608262bd850683cf191c0af81ad9f6a09ec363907d0baa1ec43a98291053e09c47f0819786c205120afc46d0d8e484c3d880f389d6536204bc46900ca025c0af81ad01e638fc2448ff881e701940cb81e70006055417f817101e5079e7f284891c69057e02a815f03ce3fe47e28ecd28c20bfc104900083cf01540f382d304f611b47689461236a150476e41e783ce3f2a0afcfdd1fca3eeca3092ab0922057a04bc46900ca0a943238065012e11ae71784891fb1025e032846b09e6019483e86c724261ccc3c884671a2a108404b851182da38c2235ce1309123b0a152c46b0a22)) (q (ReplayFast.packedGroup 6 0x370a0aecf5b0026379a0adc015003636120a9cde7001e38ba0a2c73f0ea6475a09ac063055e07b2098c2fb02e504ae06f820a824f0b7c0e3411987ae054a08ac3cd024d044e2668f50821f15d49ce40f18a56089a075c0dd03d5036e06d8a6281d30d5408740e789aa056a06cc4d901b1000e0fc8002806b005401a40bf802a2a8a05bc6c70f2213a41fe40a7884e0296236837a812f05b40018f6f075a3da421380971ef21254684841108ce1e5c813860907ca3d5a04bc0031eae000c1d68f691ede025c73484970d36109204bc003075a3da404b82e905b2030c00f8eb31ede109c05283391376119c30094b70d75029634d8003075a3da404b82d928ba0ba4242801f1d663d847b7842705ca01ac1b480a70522415424880a50d75029e8188273062e1d3484f90290705029602480c308ce465403f81a9023a1a04a23809983ae157204bc003075a3dbc7b4842700021e24033c17107f901961728f5e806700446e140058c8e39a2001c00500ce00cc0018021075a3ffa002c067003a008401982e5000a3b5c2658ffc800b019c009801d00320084052803300ca025c0278231013203a423880e7014e00147898e3f025602da053c04f08e2039c18f93dd0e7e1cdc38187af0e56029c0028e3f0672030c23389bb247209d4800820305f603f46268119026a140c02d81b90229029e0028df6813303741d68ecc812f0b94035823100ce004c00e801900420294019800300ca0854a2e80e9016e029c04c80e7017e37dc7898e3f0282030c02080eb012e0c5c2e087610141025e89e912f0a12110c04b83bd200103ae10082f3085a4f5a05fc3e9090a01c470e4099891238746c580991c7d029e18f93dd0e761cf4813876327ae0804050406780ce029c01980031fa9019e053803300060b9480682e5014a02fc27a806b01d60374032804f0816029c019800301e23c742558fff00ce392c095819b04520cf48b493f9131503c618f945b20fa464436e86c720261d4c3b282910f6205141b0841705f103ae17280a5017e13d40358065000600cc05380eb01be013c76d82ff20fa1ae439f80f1067a00147ff80671c9605c428240f1a9de12b480940eb8d8e41f43d887651e3a3b6c18f945b23220bfc8098291032e0be205fc0eb017e0374032804f014e00cc00182fc81d703ac05380a50066000c03282e501e201ac80383eb08e903c602c80f1053e0bfc76f93431da503c683e876500b2028410b827c81d7029c0198003042a3c740b68ab2817f0b9405284f500d5029e22f80a5a8ba00cc03280a5004200647ee846f1c69029600180331fe20b947f580651f76029471a8049014e00147ee40a78066000c7f882e51fd608c40538451017d03a670c846f1d9902de716846f1f890296118940704f602dc399908107a23fcc3d780a481cf151c1f48ff8817f147c7f940a7853200cea2e8647075a00ca052c291032d00ce052800300ca0b9405380330042006400e801308d63ed47ef8e2f1d82379c28582310186025c7f080bf00d626ec19c82750b121d34300845b04dd02fe7f080c30092142c043854f0b121ea43df931926be13bc248846709e241549b88131056241e2019c0a7000602fc01984a10d72039c0b685891fb1039e052907d0e7e170418d823120720bec90c943704da0a6c13c827704ea1ae4814817d09420194172941b01d201ac28880e701d6066c6388c4d033e13f40f940e78d7240a4a0d921904ea00043c484f3239a484c1fe8467084246546f480e71be103ae1818c8118fa433a074c6c10e22153c0b2816302261f0427985b1060500ce05f80a7014a019404382e51a16343c7da84db0a1603a407893a114ea00cc714806b1d76119c19c8dde817f029c052800300ca08547ef86b90d7a40a43d580bf1c6e03ac7f3850b275246dc2108def1a2252f41b7836c81d7122471b40bf81e65292053c0a50006019404382e51fb63ee469a8d391fda00840be8e33095200cc28593a114ea37ac0758ec508ce0ce2052c3ad014e000c03282e5017e029411880e902ba3ed47838e2f0092057c00e8013001a3b046f3812b028201ac6889299253a15740bb93771fc105de9ad90a3099d057e118800300ca0b940bb806b02563b04225815e82ef08140afc5890d7105760528231017e029c03282e508a203c403594f720521ce49ab85c10a120c5c5d784ad1e1d03c601082a681d308c407881f71f69029605f80a700060b947868fdf00420a9c03580f11c6e02940f38dee814b01940e4804f00063f7c010840b05ca12140618865015a0a4453280c3297a00fc94c929d14d203a405240f18042057a05fc0a70816000c03282e5042a3ee47858fed1fb608c40108427017e38cc07580f104ca111c491847481e31214061843910c903ae17280031f720cc42c386b8817f3f6c13d81711819029e0018065042a029c00c801d002602fc07584891c36384c04c8d8481d702fc053801900ca11bc27240bf814e0064010846b00c9029e1d6800300ca029c7da8fdf1fb23c1c9a184a11fc1029e053800300ca0b9427980eb01e2529405f815d0912386a0aec3eb17461b54210849107fa1e343d59319027311d403540bf89e65294001806505ca3f9c7848e31239a01246f480c3090a02fc0e48865015a12448fd8b9f24f103c67858fe31fda2e8c1188421181a) (q (ReplayFast.packedGroup 6 0x1a1c2a48197207e38c423380c3025d04c603d84f1041a011c9648ec3026237a2085c647037208c417286ff02163ed40109497033a01ec27880a91dfa0f1488c8ddf008e3ef2085c6ff292e0674130800700f613c4054810b004207b402381ab028e1a1c2a4903f08ce18243018275034a4a3c9718169234d07b601084091be20f14787410b9fc21254783850b17920c1400c801d02ba119c71783391d8102a6054810b041a07b2122d379288d06e6323823105ca3f8c03d84f10dfe3f6ca4b819d004209143c581b91bd6011c0548fed22323c2a0dcc6d9205210a41e2841303723c2a122c39d1a2a37ac21380471fd908f60ae8408846300547ae422f845235520eec11d03ba238c326863900d1060615b93d511c61a6c0c0420da92e092c877866f00c60c44326419d823a027c1eb8374830318ec08b8682815306ac0a3804f039206740068185015208320a3c371022e03e49ba409f823a0dd404f811d288e474a04fc11d07164b22023c1ab292e43bc12894b1070e045c0318147013e011c3438419030106760d5804f0392513c1598714813f094492e804f033a051c0cf818d030a155404f9383010907b60e481ec825f0b2c097422d82563de2113c019003a384210fc0151edd06fe0df92b5049a01148bc853b12f904be1ec812e83db352c6aa9261055a09aa09bc1371aa6481a0cac04f08e105f601093fa829f030c9d9414784a2110433a40478b9a10fc0659373008d04f618786528273063c6b4818682571834095412f807e06fc031412b82da0054044410b83920ccc09e9261149d00de199803681133d74037c6471edd017e29e865c806f04f409781bf03b500960a3851501ed0056a2e8089002a009401b806f1eae3da408584951dd63d8402f8f49053e0c7ca2d84e121121cfc1f9821e80bf042c24a812b05d204e47bb84270d761044233879700be409c3048549237e1a1a09cd4b124ba43bc197829103de0e62095d389247a3ddc21094a282170b947b9406f890200dc03780650c8e3b947a1850b053e042a037c037002a0094037844f092a29e4095806b099e1ea48148795045904ae24a812b0c8e3b947b1850b17920c148238349242a119c2a48e210d02012c0cd8339252e061a095d25d0522191c09c406f806e009453c82a1012252ac3238ee51c42399c00d93e2806f009401b8f691eae00547b0806f1e420b947b9849502563d240be829f203a108c02c874d07e63142095cf731eae3c841b480251ed204ac1998d4b070e44f41488f770a1209cc213919923e904ae7908f691d66007c6a5829100b101be01280371ed23d5c00a806f1ee604ac7a4829f02fa053c2118e6908da06542398e2282fb3d2414f84951d66007c1c086b9086e3dda095c03700de3dcc00a802502fa12547b48eb3003e352c6aa8387049a0b7c7bb8427019a47f4734846d022e04ac71140ef84a252f201bc48100ca113c01b81ed00d6133c2a787a90f5a1ec439c87eb0e221b24530864701dd07b6012801500ca00dc53c8495089e102c3238f43053e07b4211814f08da0b1415f8e2112da11ea0f6d2150811053e0a081c901ee0b4c06d403780ca12542278d4b052200dc035854f055241ea01bc2271a96355400a824d066601940be80371116076c09e85090c8e48549548e66806f05f46aa824d1a960ccc24a844f0816053c0e48baf006e146466684b109a60b2c3238eb103da38820bec1410666352c6aa8249065a036c0e482c0802b009400a8f6d1ef205f46e78429016f02dc86c41b98a1208ca00ac015044e02fc3cf4015804a005453c82e51ee637241178ee8802b08c401282e51ece37240358015085241f486c86b90ea6142436c82331e8e06e47af423386660f8c6aa423180de0a82117c015278101963238064845b191c7724227804a29e2111c31704cd03fe26f80e5199901862a78300804b02240128f4f00c200941728f610dfe03fc03584cf0a9e1ea43d687b10e721fac38886c914c203be24a8cc51e860a7c3d384e129de418c823861b06c60d9c19d82d121a603ba10bd0270f5607da07fcf43053e03fc09ccee50a16042e82383890a921a5434040ff87d211ec24a8e2101fe005c20440ff81fe3ac2030c065004b0b9437f86471ee63d247ab8495053e0094775831f09c2422439f84210f5e438c22a40258c8e3d5c1728f73092a1bfc7a483e9004a042c23d84751c4639a424a8773042e1d4c00b91db1d660184211410b853e3dcc0358369012e10cc3a740258216191c7ab86ff1e920b947b98dcb027239a414f84950ee6085c39f87530fe24384a17861b004a0d948524139853e0fa411180590271088e008800f1d6610747114217a47a43cc82c408981123d92105c49d25f1081621582330821080e91f8ba30a360ccc4e44201852608720fbd25909320a8ca5c942e83db13cc08641eb80063d3a0f3c0031ee5075e17b9084838f191c7cd403d97463554199803d24d106e67aa901d1ee9025e04b80031eed06de02485770af250d20d8c01b24fd06b600d80171d8106a61ee82bc8307006c0c14197803606c20c1c46d209653620adc3692055054e0ad815282fb3db400a8dce82f705ec00880171b0905ee6d2800f1c2500ce0198da500263ac2019c01d006505de73380211d0d059624c81b682bf1e6c6f380111d8105760ae8021002a) (ReplayFast.packedGroup 6 0x64e74693a91cb20ccc03d833f0d010606746840b29664a045e48e591a9608e408e417d825a03bca59864709463a12096c0ef0dfe0f6a077c12d006603bc0a3c69b04c903be09680ef00261bfc01982e500d61b1c3ce814703023fac24b817d20be3fc20c0c6c7028e4ee42518fb882fb094431b948508422e7c90541478f623f6c2648fdc825f428410b412d81de004c17286ff006604bc2059281025a48f412894b124ba10841d882310bf504be7ed80a11fb904b691e84271fda3fc42048ff481df0b9437f8033002603bc32381470d8e1e44096812f00f64034278925e828f191c7fe812d825a4dda097c251021319bc99d40ef85ca004c01980ef0c8e04240668421084e528c80980571fa9042683e87f1201e3f3c105862f06d903be17286ff0183191c0c98ffd00ae400204dc3ed013502a624b908709da4aa2050c4091fc1026e02980dd298d024e5e48e588067024c050809b02ba00cc0e283e908e5026e37f80a90127026c04980131d1a0eb4a2e922b1b2e1ae49d490290db204bc72c409b8182004c04d849701264bf424b8ded1bbe2f246d7940504ea04c2060c0c101361bfc04980a11fba004c24b869b28ba160c5e48f07056a0ccc6a582e10cbe19cc0ed40c18026024c37f809b01de125c97e8fe1047a3f7204dc6ff0026024c05080c10212026c1728feb270a517403d869b26ee13c42c18683078a11f478582e11a95030637f80930142004c084809b0852102c03d80c109e2349a097cba5046503be6f684091be1030624893f12509024e07780c100261bfc10380930c8e3a540978ea70d36098403d8681000e13c42a48181207e382c233810b272104be32380bf1d29030600980c101de125c82c908708ce152408dc6870c120d8482940ef80260eb432386c70f2201ec27882e51ffa0e746ff40c181de004a05bd20301f1028605080b7075a057205bc0b7296601aa05bc0a10026030474683ad245602dc74340c180260284a5986c70f220eb4060811b1fb64ee47ee40c19bd64ee46f640a1825e02a40508345018104be09780130d8e1e44049811b0c8e1bfc74a412f802652cc03580ef094604bc24b905908064fa2097c647075a3ff2077c0ef0d8e1e443238de3023705c41ce40ef875a064a060c64702f902a632380a88143191c0ce40938c8e367202ec1411a960ccc1f3401380ba004c3c78f5c80bb08ac3c780130dfe3f6405080c11c6252cc049805d1d110306a598fe3004211b429c40a180261e3c37f822b1d120b947f28fe31fce3f64010945d00ba05c40c08e310142098407781bf0182042c03d84fd18e226ec0f980cf0ab2046a077c2611fb205c47f180210182042c03d86090c0a119c246863b242240fc28385490a7e50b408d40c1800e05c47f18f2b023a153c9bc8375288e0e3c63340a19fb200849d58de880bb3f8c02b8fe8802705b4009806e80af1264151839904ea47dc985874d08ce1fac27c8602802705b41ac812f05ca05b411580ef00ba191c050801300ae52c492e8ff90762400c010835303de1814098863703d9004e0258013075a400c6fd8ff906da47cc35e86370ea642843d581f72011028611582e500ba01ac1b480c12962497418b829104e61d443b1843b0141030607782e504c20474003937906ea511c1eb838f238d004e0098dfa812718dc85f809303de181202ec0ef05ca05b4115864700ba077c1d680c11ff2008403d869b02161a0c302824f028d077e1d68ff90042128a060d007075a083403d8dfb1ff213c49d5405d8182191c07782e502da08ac162805d03be123c80481ed1ff20a8c010896d026205bc14282c083bf08ac0b682e501de191c060806b06d24024151849903be0e642a4828d096d030632382e5018109969c2858307b2425409a424fa42250a2126c371026903be0b686471c8608ac0b683ad0c8e0b9480180ef1ff1092e626853f01f9092623c943a846318fc160422b85ae1e3c7db420d8042004c6f942038c8e3b5a0f6d4451d3507762ad93f1030e169c41241b98622449a0d7caa50405043624a810c835707240c240478f1e011a054c02101510696185864c833b00640098d8a82fb00740098da8808f011c097c00b1781011e02382e5025d02a60098df6808f02a4172821f008e3eec7f98fe51fd612541d68fdd0042027c71a810b026301ec30484f1035d011e054821f05ca011c7e59003075a3fe401080ef1c8601ec08584c481df05c40c040478152087c17280471fae3f3c24a83ad1f8a00840988e2d00f613c469384210852109c6f180ef1fa904c624a846d021a103c27894911fa9027e166846d2829011e17280a9043e0eb4098807b09e2027c0108181008e130c085c275050a0a3407c91a6808f393424a80bf2712128c6c580471c95027ea4b9001092a0bd471f810b033a004c0be8df7037e030c0d581ef1376027a0cecfff2002125482c93bb08ce37dc30181ab05960f64947418180420b34115410b841a042c0be849e82630b94054821f075a3ff403d84f10262391401092130002119c3c4810b1a2a05a6213900c826301ec2788021059a1e4468a839d084e37fc8068047094502a617280a9025f0adc8d6926f03020772085d49721de07bc30440a98372191c085823105ca1bfc7ec8021292e0674a4b807b09e202a478481311fce034c6f481ab028e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d602f8215026a064c04dd2b3265e0a2c0ce86050612026a0ced32f051629b430282530c8905d60f19503057905a6959932f05161814184863b04d104d605a805e816f40a40ba8223236d029602580c3095e0d2a02fc01700be0eb47188fe31fb2019c0c0807b09e2065c2a486810d0e0ebc050c189248205a202fc01700be02847f783ad1fb638cc05b8fb881430eb40c9405f802e02940508093075a017c27d8e2919ea38e2052c0a101260eb402f813509e6019c04980a507ea109c0848e36826b028471a846d00ce042409a40a181260eb402f8fdd0142064e049811a8303095c90f417d8e7240a420883f9043105ee02493d882ef1b1c3c883fb24164ec4803416b87da431a0b4c0630312540a0a2c3ab00d101ce8cc8413082a0dac21391d91b32051c6fa406980c6078ca81405f835a384c00f8e2e802f05b402f8647012601a475e80171c5901a61d6805f00ce191c7e28fcb05ca38b47e7846d02f64f9c0b5405f875a0b94323809300be0bc476680171c7d017e323806709ce017c74d8e951c1605dc3638ea70f2204240b4405f8126017c0bb84a302f9017e323809300be05dc363879d0f2205140be81691c9639349ab80690d3601ec284807282fb191c08d900082d301ec27883f502d20ff20a2c09328ba051202fc64720063fe4721807b08da13c40b3805f0c120ffc804827523be1e320bdce2d1f9e12e47eb416b82123f520a2c04f04b64c4c12c926b0312073c1b9816a80d30844109927303120ae4034410984b60422033c067028a05f41d68de6828b05f403383ad028a45c47ec4145812605ec7da8e2f20fa3b04a7887dd0e7240a40a28fe1095a081411481091fbd05f61d6864700ce3f14049884500ce046c32381772001046e03d805fa6ee1a6c2ba810f00be141a033c067023645c41728e311fc6024c2ab411b82da191c0338fcb01261e6c17286471c86024c32386c70f620fbc80194d900f6152408d816782ce08220bbd07d0e7e0a7c0eb84e080cf024c3cd817705ca019c6c5855f1bfd019e2148067073e3862033c42929261e4403341778f36191c17280a5085236146d283a11bd502965df86471d8a02947094175a0521ce410093bc8263109c0984147892e12647fd40a7814e53b209ad3e71fe104c62148de480d31a9c316862709ae01a4326412d861a0a1c10940f3852207d2053d4af215902662138d0881270b948b8812d01e60c4c0538fe91f6e024c04c8e88825b029c079917121223eda079c0f30c8e0c4c05391711f96402404980991d3503ce05390910c8e45c47e540a7a91604b4846916b04ea08a40988135028e10d405380ed095a3fc47f68e370f161ea400d846d01e60ffa053cfef1fe63fd40538e38828f3ef47dc8fbb1c5203b400d84091f7d04d6098916b0452423413a831309963ed421a80931fc202647434131a2d608a40968647026204d484881470c8e03b42568e4b00361ae20a3d00f2026101c72641358c8e3f547e78e2d084e03b42368d091fad04c68b58229211a09d418984cb1f8a10d4049900101323a52096c3132591042e031811701ff073c07540998d360984846916b062601ec34082890506193434185030ce60b0c08b809881270844049821281df078c10740ed884e1a6c0768317213e0df432f40ed84361d0439b85090fb6149a06fc2b90785030601584b2816f006c67a409f8502078c08b81cb01d5026e1768268812709d4231409181be06aa032c5cd01fd00f601e81ae80bb089c29b403da47e00f202bc0471e91014e0fc8004808f011c0024033806639a49e280338066014c0b68f6e80a700cc0b693c28067001402980331e91014e002856700ca0054029869b22c1014e34d8497089e102c22c90450f52142439c84e3213d00ce00a82e51ee6025c0ba8f56803b14f4a5440138b3a0782002c005003a52cc7af8f61075a3d6ca2e8e6700260054019921514aa051c035806100ba3b92019c0a91ec10016019801d000900ce009801d002a00cca5986471ee61a6c24b866f00a6518c32f806b0a120c5c199828f1dd5014e34d866f0b0602dc32f4033875a004c00e80150c8e29e47bb869b05ca3dcc24b8424803b014c00e8033075a05da019c01d00a600840fe401d80a6007401080910dfe3b0401980131fba0b947ed805728ba024c0a3806a81270554030805d1e0d015e7ed8fb500ae3f82048c09100a600840198013075a024c04d86471ffa3f1434d814700f6098408e8681092e4ac4003938506c20dd4a23838b0a924714302938b00d2467c83d409b80a602441d6802101810246029945d01221bfc049c6470745014e077809b28ba3a340be812d0066004c02980ed01de026c0be8033002604b4746945d00a63a3c21393a91cb20ad4a2781350d36160a029c40b1d22014c7459281013e3a3c1c38092813f109c2078a4b08ce382473e810b0c11014e9f8943b0ab6134ca608052813705f4019809b013e03b6a5892030d36160c07c409f813605f437f80330026102ca2e869b01da06fc04f868281db05f404d80ef0d36160c09680130dfe191c7528427081639443e482ff04c219340768988813f0dcc126409b825a03bc00982e50c8e3a9c75084951d0a04c404f810b1c15014e04d80530122272a0bec12d01de00cc009817d28ba0604a59869b0326108421394a31d1d) (ReplayFast.packedGroup 6 0x504550800902960fac1f693b501aa03942cc83390ab903561f683eb276a00ec0a080250296079455080090106299c148814907d2038403580d508b224243d6871101d206440d3816306c21a241dc8337253e217c08d40e982f6233c0ab81ef07562702070c00b000e534206ac54f1f36015c7c28f9100420162041c0c307d6001c1f69055015a169c25884d306720222004c3eb07da00cc23f82c5057e0024010807703ea25b4022808300eb12d47d34045864a3eb201dc02503ca0fac1f68023029e035406780c308fe00ec022822904c6177403a807780ee3e8424c8fa680ef127424b8fac80eb00cc0048021057e0fac1f682c508fe038400581f5139e224c4b681e90a5e01d426383f113fe01dc07e8103224e263c0358ae900c60d0c4a58397027e1e941bf82c90e164ee467d83c880ef038402a8101025101d600589eb00ee16cc0814009857e0fac1f682c508fe0fa47cc8009028e25b201dc3eb07da035406182c5004a079423f8033019e03440e1814f01c2002c1f480550046108401d84430bba01d4304846700ee040c08282fb09e206e432480630bf20e5c31780e9020e356c1688129250a064c4518a4511b207a41a386ad070a1dfa0c9c2bf033222c432387ce8253230c0cc8a0c820f06a423f40e987d60fb4162847f00660fa44a581e70b9e051a03ac27500ea040c08282fb09e204a206ac1c3029e07941f483eb000e010401f80d504c60c6490240d5808200fc4268603007e010412e814f038603a42788229084200940f2800b07d20fac00383ed08ce03540dc8063020e03f40cd89bb03a60bec08a8a9504ea02b41b081e703da00cc23f8c0d028d041e1f6805f2562064a074c03f0082079400583e907d6001c08380e90bea192a074c0e9038106a67cc80091f3e051c8bd414f82fa0692094c5d11f2e3dfc3aa8f9e80f301e47cd412582662a82049c991125a07ec4a6406f865605f49b04025804a07aa024c3cd03510096065806f07d60fb4001802500d6191c7b98097043e057434d836928da358c0618007062e024c81891c5052245b447140258006032c037800b004a012400a814e8127030c28c812502524f6c056809305be06dc101931683ff0fa41f58007019e0b7402181c186320202037c06f0192032a0bec3e907d60d741af86790cee25f2064c3eb011a081433080c90a3a07fc0e0408d86ba0d7c9ed406f83ca0fac00383ed00de05f400180330186415405681cf066a023434d923703de4e2a104c3e907d606d49d985f510f105f603780cb01130fac00380c3153a02b40fb87e3011901be065829100de079400583eb000e000c04480150d360ac415c8063022e0cd40d0808d030902261f5808880df0fac1f6806b03d608241b482730e9a000c03780030e72030c1f58007043a00540be83170d36124404680ae841305740f5c0a103d5081e7cd8fa315263ea2101c203040b0d441a793da84070ea46b48063071a05ea100c35706aa4f6a0fec39302f507de00383b1076602b20fac3eb07da0b143e7896c83db079c8548f7f0b9e05820f3cf470b9e3e620f2cc5b008d077e3c781e503bd067685a8189033a083a0f2c005270a46f405881d683bf0f1c0028bc105ca07c462d81df1d4e191c74841df87d2111c16281e51b323a4c0ef8495139d07961f48447058a4d944e7849509a24a02017c05f005d077e214842b1d2d076e79b8e9b20123f940ad8fca83af084410982890485072e7d4801703cd071615a81bf033a49aa0dfd1bd056a018c19382b5048608920dec53b0a0d06be17391ca835b4bb400241ab869a53aa077d1c9047e03ba095c12b1e9906761218189238102961248f9a8093030c02481c9199a029402d84a502d306dc6be40b1a56a0b3a027c04f016105860238f4082bb000c00b8552829f05b400b800300dd049e32380a08237030c02480a3057a0b74093919527b652f40a5831881470ec41db83b9014602bc3318671037903b61ee82df029d02de3238fa2814305b40508003002e3d72050c00305ca02840b080171ebe02dc251801702363d840198049002a0fbc0ae80c302d2050468893db084208a41bd80ed08ce3d8c8ca807f04be06ac13f4169802e00cc1f7815d0186046c78f8f61002a1a6c2a780491dca05a47b1866f28c614d432f939b25ea016a0b4c50b084e506c1bd879907ee419205bc0a102c2005c01983ef1ec205a40ae8dc308524ea435c80b71dc905a600b803302363d8400a869b033603740cf80c30672119c1bd8421084e01042998f630282079208dc017002a0fbc08d416185ca028400b8e211ebe11b400b80151ec20dec21084271ec619bca5440cb802e000c01940a18006005c1d68f5a81270214065805a80cf3fc47f38def277e3c3202fc681075e1a1a017c1810141005e172809300be06b400b828b012602d40178169033a01ea017c161002f05b400b809300be3b0c7098ebb00ce06bc01793131d8209d423682ab02123b2a0d7c09300be3b0c7098ec9075a101c76041ad84063b1202fc16d00bd058610a8093013702d40b0809a835719bc34f819319fa197a09ac18103c64904034405f80be024c09a8169016a01ec145819d8c1215ec9ce81938d3e518a0b4c25903c603bc1098255059d058603d92b3265e0a2c0b486090af60c3c18482530a0e01a42de86a302c1)) (q (ReplayFast.packedGroup 6 0x31c401c8043018a00fc042824b060e045c07f81e2808b00e402180c501ba0034028812d24ea042a021c19b0516436a01fc0dd007200340cd804b0b9a031c03f806509a6444401f804181fa42cc8b5403f8336436c01c804b01ba0c1c0f181cf022a02ca01dc007298d00e601180390076027c4dd8029290e083a01dc143060e03f201cc19b01ba0c4c8b580fd06b642b2015c313189900a64dd84df18e1009e0f0800d222100960cd804b00fe0b9c638402381ba002e025800a802702dc7c6400d800e1212005c007001900260c680130309001e00481810046002c00380250186009c05681cf0111009e01280c30046002c00380a2804704d4004400b800e0094061800b01be00240f1806903fa084a005c025018600240038023001602b402281d5004d002e1f683eb004a008c9da84910186021c004801703ca002c1f48055052200ec01581f707720eac09980db0052038c25e84d309ae52f48bb919504b605548c582750a9200e401f8041084e3e641f08f7e80833e841f08f80807f3eac1f08f868073277442b89e7137223dc16d8595017900ae00481e502e9008e0618009000e41540578023076e009e0968068804b00ac34d80270072009434440278056009c9bb402b801207940154039801207944f6814480570fb400b847f07d60b1415f802a804b0fb40f28009002e11fc1f58025004e0b14015c02b00ee191c0fa402b87d60fb47be8f8f1f1a125c7ca82a312d9009e1f583ed0d3600ac3168599096500960f282bf0d361a0a004c1e50012009c0128087007218b431282e302de0aea01cc69b00110096004802503ca11fc34d803f0012009c82a82b1000e030c05781e50c4a0104102812127b600e413140418012009c31280c3007e333482a82b9000e02bc0f286630cbe048c046916d150e4f6a01fc009004e415415c8007018602bc0f283eb0192016a01cc0410be600fa013c043004e00e400480070092030c25784a5015a075434d862700c2145409192f5010a4f6c688865f0be24a72030c007018602b41f483eb0c4e198c32e812122da21e468840498086009c03080490b321694340404980160fac00383ed096602742e384d909a60122030c3eb000e0fb428c80e70966171c26c84d30082012603f9371028206ca021c04307da009c01c800903ca0fac044877d00920a9484f404987d60fb419a83b50752189c26b84b30b324c5a021c027007200241e683d506ea010c54e83eb07da4c5c2cc80c0808701bc0044027807200241f583ed0086034406780c301b212cc01385990b4a01240be865c8093002c00381390cc5010e01c800903ca0fac0038043015a472c0e7804900b70cd418e4049840202343264043807200241f5800707da010c0cd804900fe494c27f40438072002402183cb079a0f3c18a86a707d60fb43be800b07d2001c31384d7096616ec92980270b32141c09c81330105010e1f583ed0efa00e400483e9000e018402d807500fe068ca3a804309aa0cdc990817e8087010c1ad804080eb134c24686010172189a02dc3eb07da1df4003807d0102068c26990e50172016c313406187d60fb43be80390012001c0f7860900fa07cc0d085a5052e018a02dd29f0d0101260cd83eb07da03842cc804901a21bd2024c3eb000e01fc05690e4807300240f2803b0072012406182b900b60ce407081c301c9016e003805b288e13041ba405b87da0472024c1e5007600e4248805b0576033c024405b804a079423f803305220fa41f583ed07620eac06d80eb154201ac82b820700423e640308f9680930fac1f6877d03ca00ec01c80090c46001c15d933105be07fc4dd807d008610fc200818b0d1100ee1f5800707da0edc06c80ab0b4e4cc42e484b280730fa40f28025153e002400583eb000e0fb401d80d1019e030c15d84b30756166401c818f00d500ee00481e500160fa4003803b009216ec2de84af0b32141c01989ed031e0eac15d933107ba0b7c18a8171012501260f283e907d60fb4024877d253612cc02180410b8e0d6c16f85072922098a024c03b0012188c0058007094a0ac415c804900b6160c031820127f2023432840498b8a05a201dc0090c4200ec2468602807700241f6800707d6079401283e9153e01ac08c803900760ae4310805b27f2181496f81ee807727b425985c709a606cc03f40398c420a4424881e5001612bc01c847f2862415c092400983ca002c1f483eb000e0fb4004803b058a4ed40618045009202ac03a91770232134c15e84b103ee05e42de859f0266141c041c2090ca101d61f583ed00760b14004804501560fa40f2804901864ed4012812b0016001c03a807d2716068425883150b7a1664283818f022e05c416f809280eb00ec0f28009008a01240b781ee808b0fac1f682c501864ed400380ad0b4e12c42e684d309aa45dc8e581b4807700940f2800907d22a7c1f583ed004611fc15f807703ea25b402280a900e9008e0f280070186415405783b7057a046466680ec801300940f28007007605040a48aa10012030c0418023092202bc1db82bd066a0b744dd87e30246198a011c02503ca0fb401180d5017751ac7d44023804a00ec0a0814b03ca2a8400480830186021c0a4800700aa008c057885d076e0af419a82c705be07fc4d280bb1252177419d94650de503560f280250076) (ReplayFast.packedGroup 6 0xe401094a106660072020c02d14a100ee009802d0056002400d83ef084204c49288247027500e60168a550035004e00984a6805b004c25380210c8e316c00b8f7c805745c4010801b0026058401980410072013c7aa804500ba15b470f402180263d5c00b8f8518b6006c0098f57002e3e146f1802f1faa05c4069401d805a1ae200dc01b075a3f1200dc3ad011d006600b94cc802707e402380030023004c0088f8480275334008c16d003a00447c8844f03f2004c713801904f64fa4000806a8027004400980011f22113c0fc806b27d209d4304807b08ce122c27892131f35004e01083ad1f35004632380011e460044712800900360084009401ba7721b1c0298791001a0eb46e8806108520ddc1ce4011801200443238013875a3e2a008c27b08da006c3238ce519d251bc08887330ea6018c827906b047610c42078237046a0de41cd91528013002402380130012000c7a981271edd002600080170022191c7c6800902d60eb402482450055004600b8fa30012390c032816b1fca316c6fd800f00023cdc9f48275075a00aa004c06502d601bc03a900301de01a4004804b1da200ec01193851bf63a6c804801100aa1af2034c0751fca01d479b816b200601bc034806518b603bc0118dfb1d364e1480481db02ca29540088f151ff201c4768407580ea522ca2c407580ea191c03794a71bd101d603486471fce02d48e68fd880df005c0094069802e004c123932e80cb13dc7e5405d802e0174265811280c71d4c399928703b208ec218834106f20e6ca044005a4de0014121822100c5014e029847e80c302847c5405f81423d0a01dd45d0075016ea2e80a680ab51740974037a8ba00da01ad45d00690146a2e90ac809f51742444041a8ba121a006d45d0019006e00d8040809b07140d6404980020472014c2150051011600b806a808706fc0d6403f802e02ea01cd45d0329002e00581d6805b40a43ee82950825007617280ba8017525c0ef40018002191c005802f05ca00b405d807b09e200b40058039005a00fc71283ad1f16043400e403f875a0004016945d1f160074005943f001202ec75a801f015239bc0068dd1017e00e62968f94803b00b400e816d002500be0f8804680030004017802d00723e42000c02f001607c4000403983e2002a000c02d000100be0168047005e00061728000805f011c7c8802d801614b400b8003045a00560018017024e05747a7400b82da00740058013002e000c9e18028801700741d6800b002a00b40e3800b002a007401680012876119ca1f855b007204440178dda807350ec23393f10922111401f402d803a0eb47c58f93005a4fc4a1d943f0922119c2228e24805b00741d68f8b1f26109c7c880bb005a389400d81830a9213b49db802f1ba100b600e800901350056005801d075a00540168f911f163e4c0108427007202ec0218e2500122efc75a4043884e292c0c184950a924ddc7ca4039875a3e2c00a93f1278e50ea016c647003a002c000943b08ce4fc42488015014a4ce47d74015802a00cc7a181590001002e00e80030016191c014c01705ca025c0e5400b802e002a00ec2e5075a011c00e80390055009e42286c6803b0a2c99780270c11000605d802d0086191c022868706c2002401483ad1f0a3ae400f807b20fe1af400082750f561e243048467091a460c91c81bd0a0e3ebc00e8fb0808b00241d681710aaa1524014807b021e141c29e853f0c9a0bec3238eb9003e011477b80f7284e11fa022c173210e376424b93f908fd00b602283ad005a00ac02f828903120c2432682c30421011601f80bb0a9205c40cb8043875a071a020c46d282d00b6016803f8c8e389a016c0bb005a0eb40e3807b09e200a42368bab032e1e342a490270f561a1c91c836104764ddc7c4402d81760eb42af8f44805305b405b803905ca00b40238029009a515a014c0290073011c14191c90312045ca4f4029889e00a402a802d875a011c015c07b0c1242340b34029875a00a471d8609008e4cbc013d27524ce090408b80268053182423385630c8e002403d80471da213c4077801f12be017a013c0ef0c0a1a0c35191d0804b005c3238eb48047525c0774009801231c401180290aee156401c40238096066c06e8187004a00240148c711376313407e824b0af6008c04281d1039a035c1ee8150804b34141b98371001226ec185806305de1812005c0a11e9d0026004837301d60eec34140098336012c06e8025004e0774013819b00960374012802b008e09d400483610196002c23380bb007e152441280f5030d002e01680250336012c06e800b223900b6012802b008e066c02580dd004e0024065836104ea16fc41285490ab602ec01f8467005a01fa01fcbdb29a5009e01380fd028607ba013c30b03dd009602580dd004a0e4401381c90356018c08f81ae804f012c0cd8027004a00fc063807f09a60c2c08f80b2807f012c0cd80dd004e061c2aa819f0073070c042402781ba066c0e880390b8a140c013403983a200940cd804b03860214063807f0616134c08f804e804b0374006819b01fa00948568831034900966268503049603f40cd804b01ba02440e48143030e045c0cf802500ca0212015c19b0096037401c800d0056061c0e781c9211a0a040f1906f060e0102015c559007e15d4015403f808a))) (q (q (ReplayFast.packedGroup 4 0x45c400493b7284e4eec24a850b00163f84783830f00850066959805a802f414c009400d9d9a37dc09b8f12800f001c00a801700f1001e00a800702d600fa003c015000e005c00081710c8e3c8c2a781971c4a0a2ca4580250c12007c2db400782d6005c05d800708ce11b4304828b1c4d001e0b68017017600643c68009003612449258dd9001a09840038e27021211247d7400d8012005c05d8fb1058a02640068faf1c4e096c28081b08037005c05d801b2496376400e8fb101323ebc989825b04c24c3c30089ea803b098496989eb000e137492b93768037004c00b84951f621a6c316829126ee152422b87b10d92318200cc013002e409c3d5845708aa1524248816d001248e47d8869b262e18b41b0921c802b004c023805f002a191c02b4015802a3da400982e51ee60064711846d05d202840b68009043e524c9f387b11eee006c0008f208037004c9f4805904ea03ca00cc013014205b4004821f0066003416c8dcb279e1244014912500020a4402c8f20802700840098019005e008401594a1002645ac846802d239200741898051072a090c1208229008200ec00d80350fd217b433280f9219900ae00e802b0012008400d80390c8e3bf49d08eba80730074020802b0012008400d8ebf277e3c0a00ec22f002607c401580090076) (ReplayFast.packedGroup 3 0x182ca47922e801b003418791bb01f1003610991c9292e0622005c0671d91000689f8013033a0f2c85a8001009a07c484682750016352c01e803705ca0a44004850900e609ba005d4970339000600090b5033a0f2c1898018800b00540038005001605ac04a400ba9663ff2002c007002a006c0008f35001600347ee8c5b1bee0014009948b211a38fc13a800f27d1001600981df18b60da43db815b002e400493a8213061e4e14002400d8016077c0008f35062e0cbc1998c5b033a3c4c0dd800c8017021ca4b91bb0162002a00dc015000e07c400a80070c8e316c00d815f2916054a00dc0011e52153c62d8de71fbe)) (q (ReplayFast.packedGroup 2 0x5dc066923d21b21e44249849b0a120ff42b480f10036007400c816b1dad00766508c9d0a1d006e0b58dfe803300c40458136802f2f0c32393a906663aaa009c78f000d003e00a8007000a47240008c5b0f3643740b7818908a5003600a80072392008c006926f14b20f5ca4e8001051205ac09e816700da) (q (ReplayFast.packedGroup 1 0x540038005001a003c009800118b6002400b842708520ccc01780fb0015005e0ef800118b61e6c0048017062e0ca4199832f005e05340778447004e) (ReplayFast.packedGroup 0 0x140018000800b00140088000800b011c0fc8001875a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30304 : (runProg 6 (evenMask 217) (s30304,get4 s30304 0) p30304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h85 h89 h105 h114 h115 h118 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u122 (R u118 Z3189 118) 122) 125)
  have good : Claims4 f s30304 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3832,(R Z7750 u105 105),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z900,Z4626,Z900,Z900⟩,⟨Z1749,Z6000,Z1749,Z1749⟩,⟨(R u118 Z2776 118),Z6857,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z296 u66 66),Z4066,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1133,Z4771,Z1133,Z1133⟩,⟨(R u118 Z1960 118),(R Z6191 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u126 126),(R Z7109 u85 85),(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u126 126),(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u126 126)⟩⟩,⟨⟨Z504,Z4228,Z504,Z504⟩,⟨Z1328,Z5061,Z1328,Z1328⟩,⟨Z2180,Z6425,Z2180,Z2180⟩,⟨Z3427,(R (R Z7336 u85 85) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z660,(R Z4416 u126 126),Z660,Z660⟩,⟨(R u32 Z1531 32),Z5250,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2399 u126 126),Z6717,(R Z2399 u126 126),(R Z2399 u126 126)⟩,⟨Z3617,(R Z7569 u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z984 u115 115),Z4674,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2823,(R Z6948 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z335,(R Z4114 u126 126),Z335,Z335⟩,⟨Z1163,Z4807,Z1163,Z1163⟩,⟨Z2007,(R Z6267 u105 105),Z2007,Z2007⟩,⟨(R u125 Z3251 125),(R Z7145 u105 105),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z544,Z4274,Z544,Z544⟩,⟨Z1377,Z5096,Z1377,Z1377⟩,⟨(R u48 Z2243 48),(R (R Z6466 u85 85) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3462,(R Z7404 u105 105),Z3462,Z3462⟩⟩,⟨⟨Z705,Z4478,Z705,Z705⟩,⟨(R u32 Z1578 32),Z5332,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),Z6744,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3654,Z7597,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3988,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1016,Z4720,Z1016,Z1016⟩,⟨Z1864,Z6106,Z1864,Z1864⟩,⟨(R u118 Z2882 118),Z7001,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z379,Z4158,Z379,Z379⟩,⟨(R Z1198 u85 85),Z4910,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),(R Z6357 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3323,(R Z7238 u89 89),Z3323,Z3323⟩⟩,⟨⟨Z593,Z4310,Z593,Z593⟩,⟨(R u32 Z1424 32),Z5148,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R Z6518 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3506,(R Z7489 u85 85),Z3506,Z3506⟩⟩,⟨⟨Z746,Z4536,Z746,Z746⟩,⟨(R u32 Z1634 32),Z5548,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2475 112),(R Z6794 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3703,(R Z7643 u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z266,Z4026,Z266,Z266⟩,⟨Z1036,Z4751,Z1036,Z1036⟩,⟨(R Z1920 u117 117),Z6136,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z7064,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨(R u96 Z1235 96),Z4927,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6402 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3375,Z7307,Z3375,Z3375⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4374,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1466,Z5212,Z1466,Z1466⟩,⟨(R u48 Z2349 48),Z6578,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3555,(R (R Z7515 u89 89) u105 105),Z3555,Z3555⟩⟩,⟨⟨Z775,(R Z4582 u126 126),Z775,Z775⟩,⟨(R u96 Z1654 96),Z5903,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2646,(R Z6819 u85 85),Z2646,Z2646⟩,⟨Z3763,(R Z7693 u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R Z7778 u105 105),(R u65 Z31 65)⟩,⟨(R (R Z908 u17 17) u50 50),Z4638,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6006,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126),(R Z6890 u89 89),(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126),(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126)⟩⟩,⟨⟨Z308,Z4078,Z308,Z308⟩,⟨(R u118 Z1139 118),Z4776,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1967 118),(R Z6205 u105 105),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),(R Z7119 u89 89),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩⟩,⟨⟨(R Z510 u66 66),Z4236,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u122 Z1348 122),Z5066,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,⟨Z3434,(R Z7344 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z667,Z4432,Z667,Z667⟩,⟨(R u32 Z1535 32),Z5259,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),Z6722,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3632,(R Z7574 u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨Z989,(R Z4686 u126 126),Z989,Z989⟩,⟨Z1822,Z6061,Z1822,Z1822⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6971 u85 85) u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z342,Z4126,Z342,Z342⟩,⟨Z1167,Z4818,Z1167,Z1167⟩,⟨Z2016,(R Z6302 u85 85),Z2016,Z2016⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7159,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z557,Z4284,Z557,Z557⟩,⟨(R u123 Z1395 123),Z5107,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u48 Z2253 48),(R Z6478 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3467,(R Z7434 u89 89),Z3467,Z3467⟩⟩,⟨⟨Z715,Z4488,Z715,Z715⟩,⟨(R u96 Z1599 96),(R Z5361 u126 126),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2437 112),(R Z6757 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3663,(R Z7605 u105 105),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3996,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1021,(R Z4732 u126 126),Z1021,Z1021⟩,⟨Z1868,Z6114,Z1868,Z1868⟩,⟨(R u122 Z2988 122),Z7012,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z385,Z4166,Z385,Z385⟩,⟨(R u32 Z1203 32),Z4914,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2044 48),Z6362,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3328,(R Z7242 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z605,Z4330,Z605,Z605⟩,⟨(R u32 Z1431 32),(R Z5170 u126 126),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z6538,Z2295,Z2295⟩,⟨Z3515,(R Z7494 u105 105),Z3515,Z3515⟩⟩,⟨⟨Z761,Z4554,Z761,Z761⟩,⟨(R u32 Z1642 32),Z5581,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),Z6798,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3715,(R Z7652 u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,⟨Z1040,Z4757,Z1040,Z1040⟩,⟨Z1925,(R Z6141 u105 105),Z1925,Z1925⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7088 u105 105),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z473,Z4200,Z473,Z473⟩,⟨(R u96 Z1242 96),Z4933,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u57 Z2086 57),(R Z6407 u89 89),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z7312,Z3385,Z3385⟩⟩,⟨⟨Z646,Z4388,Z646,Z646⟩,⟨Z1483,Z5216,Z1483,Z1483⟩,⟨(R u48 Z2359 48),Z6588,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3564,(R Z7524 u105 105),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4590,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6830 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3799,(R Z7701 u89 89),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,Z7804,(R u1 Z37 1)⟩,⟨(R (R Z933 u66 66) u114 114),Z4652,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6029,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2796,(R Z6905 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4090,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1148,(R Z4782 u126 126),Z1148,Z1148⟩,⟨Z1977,(R Z6246 u85 85),Z1977,Z1977⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7124 u89 89),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z522,(R Z4248 u126 126),Z522,Z522⟩,⟨(R u122 Z1352 122),(R Z5071 u126 126),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R Z2214 u59 59),(R (R Z6452 u85 85) u89 89),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3446,Z7353,Z3446,Z3446⟩⟩,⟨⟨Z671,Z4444,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5271,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),Z6734,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3641,(R (R Z7581 u89 89) u105 105),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3886,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z993,Z4694,Z993,Z993⟩,⟨Z1844,(R Z6074 u105 105),Z1844,Z1844⟩,⟨(R Z2864 u54 54),(R Z6983 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z349 u67 67),Z4136,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1184,Z4868,Z1184,Z1184⟩,⟨Z2024,Z6314,Z2024,Z2024⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7204 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z563 u67 67),Z4292,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u123 Z1405 123),Z5114,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2261 48),(R Z6497 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3493,(R Z7438 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z719,Z4498,Z719,Z719⟩,⟨(R u96 Z1603 96),Z5402,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),Z6769,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3670,(R Z7614 u105 105),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,Z4736,Z1025,Z1025⟩,⟨Z1873,(R Z6124 u85 85),Z1873,Z1873⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7046 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z392,Z4174,Z392,Z392⟩,⟨(R u32 Z1212 32),Z4918,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z6370,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3337,(R Z7258 u105 105),Z3337,Z3337⟩⟩,⟨⟨Z616,Z4348,Z616,Z616⟩,⟨(R u96 Z1445 96),Z5194,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2318 u61 61),Z6546,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3522,(R Z7502 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z765,Z4562,Z765,Z765⟩,⟨(R u96 Z1646 96),(R Z5691 u126 126),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z6807 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3735,(R Z7661 u85 85),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z282,Z4048,Z282,Z282⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4761,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1950 u54 54),Z6148,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7097,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R Z483 u9 9),Z4210,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1255,Z4940,Z1255,Z1255⟩,⟨Z2136,Z6413,Z2136,Z2136⟩,⟨Z3393,(R Z7321 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z651,Z4398,Z651,Z651⟩,⟨(R u125 Z1502 125),Z5225,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2363 48),Z6606,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4602,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5978,Z1723,Z1723⟩,⟨Z2672,(R Z6835 u89 89),Z2672,Z2672⟩,⟨Z3824,(R (R Z7712 u89 89) u105 105),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4666 u126 126),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1812 u115 115),Z6037,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R Z2812 u51 51),(R Z6910 u105 105),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z328,Z4102,Z328,Z328⟩,⟨Z1155,Z4799,Z1155,Z1155⟩,⟨Z1993,Z6261,Z1993,Z1993⟩,⟨(R Z3236 u59 59),Z7133,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4260,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1362,Z5082,Z1362,Z1362⟩,⟨(R u123 Z2234 123),(R Z6460 u85 85),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3455,(R Z7370 u105 105),Z3455,Z3455⟩⟩,⟨⟨Z697,Z4458,Z697,Z697⟩,⟨(R u32 Z1573 32),(R Z5290 u126 126),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),Z6738,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3647,Z7589,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,⟨Z1005,Z4710,Z1005,Z1005⟩,⟨Z1854,Z6085,Z1854,Z1854⟩,⟨(R u118 Z2869 118),(R Z6988 u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z354,Z4150,Z354,Z354⟩,⟨Z1194,Z4906,Z1194,Z1194⟩,⟨Z2028,(R Z6324 u105 105),Z2028,Z2028⟩,⟨Z3319,(R Z7220 u105 105),Z3319,Z3319⟩⟩,⟨⟨Z579,Z4300,Z579,Z579⟩,⟨(R u32 Z1414 32),Z5138,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),(R Z6503 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3500,Z7455,Z3500,Z3500⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R u96 Z1607 96),Z5524,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2471 48),Z6775,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3680,(R (R Z7635 u85 85) u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,⟨Z1030,Z4742,Z1030,Z1030⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6130,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u123 Z3035 123),(R Z7057 u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z405,(R Z4184 u126 126),Z405,Z405⟩,⟨(R u32 Z1219 32),Z4922,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),Z6378,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3352,Z7268,Z3352,Z3352⟩⟩,⟨⟨Z622,(R Z4362 u126 126),Z622,Z622⟩,⟨(R u96 Z1452 96),Z5202,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u125 Z2337 125),Z6570,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3533,(R Z7506 u85 85),Z3533,Z3533⟩⟩,⟨⟨Z771,Z4570,Z771,Z771⟩,⟨(R u96 Z1650 96),Z5765,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2520 113),(R Z6811 u105 105),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3759,(R Z7688 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z289,Z4056,Z289,Z289⟩,⟨Z1100,Z4767,Z1100,Z1100⟩,⟨(R u118 Z1956 118),Z6182,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u123 Z3088 123),Z7101,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨Z491,Z4218,Z491,Z491⟩,⟨(R (R Z1275 u9 9) u17 17),Z5015,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u122 Z2176 122),Z6418,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3399,Z7326,Z3399,Z3399⟩⟩,⟨⟨Z656,Z4406,Z656,Z656⟩,⟨(R u32 Z1520 32),(R Z5233 u126 126),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R Z6630 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3613,(R Z7548 u105 105),Z3613,Z3613⟩⟩,⟨⟨Z883,(R Z4616 u126 126),Z883,Z883⟩,⟨(R (R Z1733 u33 33) u50 50),Z5992,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6842,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3828,(R Z7734 u105 105),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R Z7769 u105 105),(R u65 Z28 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4630,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1759 u114 114),(R Z6002 u105 105),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126),(R Z6863 u105 105),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126)⟩⟩,⟨⟨(R Z298 u66 66),Z4068,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u118 Z1134 118),Z4773,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1962 118),Z6198,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u126 126),(R Z7110 u85 85),(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u126 126),(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u126 126)⟩⟩,⟨⟨(R Z506 u66 66),Z4230,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1330 u58 58),Z5063,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u122 Z2181 122),Z6426,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3428,(R Z7337 u85 85),Z3428,Z3428⟩⟩,⟨⟨Z663,Z4418,Z663,Z663⟩,⟨(R u32 Z1532 32),Z5253,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,⟨Z3618,(R Z7570 u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R (R Z985 u67 67) u115 115),Z4678,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1819,Z6050,Z1819,Z1819⟩,⟨Z2833,(R Z6952 u105 105),Z2833,Z2833⟩⟩,⟨⟨Z336,(R Z4116 u126 126),Z336,Z336⟩,⟨Z1164,Z4814,Z1164,Z1164⟩,⟨Z2010,Z6293,Z2010,Z2010⟩,⟨(R u125 Z3252 125),Z7146,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z545,Z4276,Z545,Z545⟩,⟨(R Z1383 u59 59),Z5098,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2247 48),(R (R Z6467 u85 85) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3463,(R Z7412 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z706,Z4482,Z706,Z706⟩,⟨(R u32 Z1579 32),Z5336,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),Z6751,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3658,(R Z7598 u105 105),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3990,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1017,(R Z4722 u126 126),Z1017,Z1017⟩,⟨Z1865,Z6109,Z1865,Z1865⟩,⟨Z2885,(R Z7002 u105 105),Z2885,Z2885⟩⟩,⟨⟨Z380,Z4160,Z380,Z380⟩,⟨Z1199,Z4911,Z1199,Z1199⟩,⟨(R u48 Z2038 48),(R Z6358 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3325,(R Z7239 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z594,Z4318,Z594,Z594⟩,⟨(R u32 Z1425 32),Z5157,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),Z6533,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3508,(R Z7490 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z747,Z4538,Z747,Z747⟩,⟨(R u32 Z1635 32),Z5550,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2476 112),(R Z6795 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3706,(R Z7644 u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z267,Z4028,Z267,Z267⟩,⟨Z1037,Z4752,Z1037,Z1037⟩,⟨(R Z1922 u117 117),Z6137,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),(R Z7075 u105 105),(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z470,Z4194,Z470,Z470⟩,⟨(R u96 Z1236 96),Z4928,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6404 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3378,(R Z7308 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4382,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1474,Z5213,Z1474,Z1474⟩,⟨(R u48 Z2350 48),Z6580,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3559,(R Z7516 u89 89),Z3559,Z3559⟩⟩,⟨⟨Z777,(R Z4584 u126 126),Z777,Z777⟩,⟨(R u96 Z1655 96),(R Z5907 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2647,(R (R Z6822 u85 85) u105 105),Z2647,Z2647⟩,⟨Z3764,(R Z7697 u89 89),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,Z7783,(R u65 Z32 65)⟩,⟨Z920,(R Z4642 u126 126),Z920,Z920⟩,⟨Z1765,Z6007,Z1765,Z1765⟩,⟨(R (R u118 (R Z2786 u114 114) 118) u126 126),(R Z6894 u105 105),(R (R u118 (R Z2786 u114 114) 118) u126 126),(R (R u118 (R Z2786 u114 114) 118) u126 126)⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨(R u118 Z1140 118),Z4777,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1969 118),(R Z6206 u105 105),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R (R Z3179 u54 54) u58 58) u61 61),(R Z7120 u89 89),(R (R (R Z3179 u54 54) u58 58) u61 61),(R (R (R Z3179 u54 54) u58 58) u61 61)⟩⟩,⟨⟨Z512,Z4238,Z512,Z512⟩,⟨(R u122 Z1349 122),Z5067,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2204,(R (R Z6449 u85 85) u89 89),Z2204,Z2204⟩,⟨Z3437,(R Z7345 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z668,Z4434,Z668,Z668⟩,⟨(R u96 Z1546 96),Z5261,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),(R Z6724 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3633,(R Z7578 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨Z990,(R Z4688 u126 126),Z990,Z990⟩,⟨Z1828,Z6066,Z1828,Z1828⟩,⟨(R Z2838 u115 115),(R Z6972 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z346,Z4130,Z346,Z346⟩,⟨Z1173,(R Z4847 u126 126),Z1173,Z1173⟩,⟨Z2019,(R Z6306 u89 89),Z2019,Z2019⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7177 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z559 u67 67),Z4286,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u123 Z1396 123),Z5109,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u48 Z2255 48),(R Z6480 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3488,(R Z7435 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z716,Z4490,Z716,Z716⟩,⟨(R u96 Z1600 96),Z5374,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),Z6765,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3665,Z7606,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3998,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1022,Z4733,Z1022,Z1022⟩,⟨Z1869,Z6118,Z1869,Z1869⟩,⟨(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126),(R Z7016 u105 105),(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126),(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126)⟩⟩,⟨⟨Z386,Z4168,Z386,Z386⟩,⟨(R u32 Z1206 32),Z4915,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z6366,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3331,(R Z7244 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z606,Z4340,Z606,Z606⟩,⟨(R u32 Z1432 32),(R Z5176 u126 126),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2304,Z6540,Z2304,Z2304⟩,⟨Z3517,Z7495,Z3517,Z3517⟩⟩,⟨⟨Z762,Z4556,Z762,Z762⟩,⟨(R u96 Z1643 96),Z5666,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z6799 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3716,(R (R Z7653 u85 85) u105 105),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z276,Z4038,Z276,Z276⟩,⟨Z1041,Z4758,Z1041,Z1041⟩,⟨Z1929,(R Z6142 u105 105),Z1929,Z1929⟩,⟨(R Z3077 u59 59),Z7089,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z475,Z4202,Z475,Z475⟩,⟨(R u96 Z1244 96),Z4936,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u57 Z2089 57),Z6409,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7313 u105 105),Z3386,Z3386⟩⟩,⟨⟨Z647,Z4390,Z647,Z647⟩,⟨(R Z1488 u61 61),Z5217,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u48 Z2360 48),(R Z6601 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3566,Z7525,Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4592,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5970,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6831 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3820,(R (R Z7705 u89 89) u105 105),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7819 u105 105),(R u1 Z38 1)⟩,⟨(R (R Z934 u66 66) u114 114),Z4654,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6030,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2797,(R Z6906 u89 89),Z2797,Z2797⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4092,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1149,Z4784,Z1149,Z1149⟩,⟨Z1984,(R Z6250 u89 89),Z1984,Z1984⟩,⟨(R (R Z3184 u54 54) u58 58),Z7129,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z531,Z4250,Z531,Z531⟩,⟨(R u122 Z1353 122),Z5072,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u123 Z2223 123),(R Z6454 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3451,(R Z7355 u105 105),Z3451,Z3451⟩⟩,⟨⟨Z676,Z4446,Z676,Z676⟩,⟨(R u96 Z1557 96),(R Z5275 u126 126),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),Z6735,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3642,(R Z7582 u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3974,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z999,Z4696,Z999,Z999⟩,⟨Z1845,(R Z6075 u105 105),Z1845,Z1845⟩,⟨Z2865,(R Z6984 u89 89),Z2865,Z2865⟩⟩,⟨⟨(R Z351 u67 67),Z4138,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1191,Z4870,Z1191,Z1191⟩,⟨Z2025,Z6317,Z2025,Z2025⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7208 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z564 u67 67),Z4294,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u123 Z1406 123),Z5131,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2269 112),(R Z6498 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3495,(R Z7440 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z720,Z4500,Z720,Z720⟩,⟨(R u96 Z1604 96),Z5422,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2464 48),Z6770,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3674,Z7619,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1027,Z4737,Z1027,Z1027⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6125 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R u122 (R (R Z2997 u114 114) u121 121) 122) u126 126),Z7054,(R (R u122 (R (R Z2997 u114 114) u121 121) 122) u126 126),(R (R u122 (R (R Z2997 u114 114) u121 121) 122) u126 126)⟩⟩,⟨⟨Z398,Z4176,Z398,Z398⟩,⟨(R u32 Z1215 32),(R Z4919 u126 126),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),Z6372,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3339,Z7259,Z3339,Z3339⟩⟩,⟨⟨Z617,Z4350,Z617,Z617⟩,⟨(R u96 Z1446 96),Z5195,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2319 u61 61),Z6548,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3524,(R Z7503 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z766,Z4564,Z766,Z766⟩,⟨(R u96 Z1647 96),(R Z5703 u126 126),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),Z6808,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3741,(R Z7663 u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z283,Z4050,Z283,Z283⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4762,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1951,Z6154,Z1951,Z1951⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7098,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨(R Z484 u9 9),Z4212,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u57 Z1258 57),Z4946,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨Z3394,Z7323,Z3394,Z3394⟩⟩,⟨⟨Z652,Z4400,Z652,Z652⟩,⟨(R u125 Z1508 125),Z5226,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2364 48),Z6608,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3591,(R Z7539 u105 105),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4604,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1725,(R Z5982 u85 85),Z1725,Z1725⟩,⟨Z2673,Z6839,Z2673,Z2673⟩,⟨Z3825,(R (R Z7714 u89 89) u105 105),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4668 u126 126),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6038,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6921 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,⟨Z1159,Z4803,Z1159,Z1159⟩,⟨Z1995,Z6262,Z1995,Z1995⟩,⟨(R u125 (R u123 Z3248 123) 125),(R Z7138 u105 105),(R u125 (R u123 Z3248 123) 125),(R u125 (R u123 Z3248 123) 125)⟩⟩,⟨⟨(R Z537 u3 3),Z4262,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨Z1368,Z5088,Z1368,Z1368⟩,⟨(R u123 Z2235 123),(R Z6462 u85 85),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3456,Z7371,Z3456,Z3456⟩⟩,⟨⟨Z702,(R Z4462 u126 126),Z702,Z702⟩,⟨(R u32 Z1574 32),(R Z5296 u126 126),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),Z6739,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3649,(R Z7590 u105 105),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z186,Z3982,Z186,Z186⟩,⟨Z1010,(R Z4714 u126 126),Z1010,Z1010⟩,⟨Z1856,Z6086,Z1856,Z1856⟩,⟨(R u118 Z2870 118),Z6992,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z374,Z4152,Z374,Z374⟩,⟨(R Z1195 u85 85),Z4907,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2029,Z6334,Z2029,Z2029⟩,⟨Z3320,(R (R Z7227 u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z588,Z4302,Z588,Z588⟩,⟨(R u32 Z1418 32),Z5140,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2279 112),(R Z6504 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3501,(R Z7461 u105 105),Z3501,Z3501⟩⟩,⟨⟨Z735,Z4520,Z735,Z735⟩,⟨(R u96 Z1608 96),(R Z5530 u126 126),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2472 112),Z6784,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3684,(R (R (R Z7636 u85 85) u89 89) u105 105),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z262,Z4018,Z262,Z262⟩,⟨Z1031,Z4743,Z1031,Z1031⟩,⟨Z1899,Z6132,Z1899,Z1899⟩,⟨(R u123 Z3044 123),Z7059,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1221 32),Z4923,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),Z6385,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3357,(R Z7272 u105 105),Z3357,Z3357⟩⟩,⟨⟨Z628,(R Z4364 u126 126),Z628,Z628⟩,⟨(R u96 Z1456 96),Z5208,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u125 Z2341 125),Z6572,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3534,(R Z7512 u89 89),Z3534,Z3534⟩⟩,⟨⟨Z772,Z4574,Z772,Z772⟩,⟨(R u96 Z1651 96),Z5767,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z6812,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,⟨Z3760,(R Z7689 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z293,Z4058,Z293,Z293⟩,⟨Z1101,Z4768,Z1101,Z1101⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨(R u122 Z3092 122),Z7103,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z497,Z4220,Z497,Z497⟩,⟨Z1307,Z5057,Z1307,Z1307⟩,⟨Z2177,Z6419,Z2177,Z2177⟩,⟨Z3417,Z7328,Z3417,Z3417⟩⟩,⟨⟨Z657,Z4408,Z657,Z657⟩,⟨(R u32 Z1522 32),Z5236,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R Z6638 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3614,Z7553,Z3614,Z3614⟩⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨(R (R Z1735 u33 33) u50 50),Z5994,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6849 u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3829,Z7737,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3858,Z7770,(R u65 Z29 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z4634,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6003 u105 105),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126),(R Z6865 u105 105),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126)⟩⟩,⟨⟨(R Z299 u66 66),Z4070,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u118 Z1137 118),Z4774,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1963,Z6201,Z1963,Z1963⟩,⟨(R (R u125 (R Z3154 u121 121) 125) u126 126),(R (R Z7111 u85 85) u105 105),(R (R u125 (R Z3154 u121 121) 125) u126 126),(R (R u125 (R Z3154 u121 121) 125) u126 126)⟩⟩,⟨⟨(R Z507 u66 66),Z4232,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1333 u58 58),Z5064,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 Z2182 122),Z6428,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3430,(R Z7339 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z665,Z4422,Z665,Z665⟩,⟨(R u32 Z1533 32),(R Z5256 u126 126),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),(R Z6720 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3619,(R (R Z7571 u85 85) u105 105),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z157,Z3880,Z157,Z157⟩,⟨(R (R Z986 u67 67) u115 115),Z4680,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1820,(R Z6054 u85 85),Z1820,Z1820⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6960 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z340,Z4122,Z340,Z340⟩,⟨Z1165,Z4816,Z1165,Z1165⟩,⟨Z2013,Z6294,Z2013,Z2013⟩,⟨(R u123 Z3254 123),(R Z7152 u105 105),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z548,Z4278,Z548,Z548⟩,⟨(R Z1385 u59 59),Z5105,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2248 48),(R (R Z6468 u85 85) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3464,(R Z7416 u105 105),Z3464,Z3464⟩⟩,⟨⟨Z707,Z4484,Z707,Z707⟩,⟨(R u32 Z1580 32),Z5337,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R Z6753 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3660,Z7599,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3992,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1018,(R Z4724 u126 126),Z1018,Z1018⟩,⟨Z1866,Z6110,Z1866,Z1866⟩,⟨Z2891,(R Z7009 u105 105),Z2891,Z2891⟩⟩,⟨⟨Z382,Z4162,Z382,Z382⟩,⟨(R Z1200 u85 85),Z4912,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6359 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3326,(R Z7240 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z595,Z4322,Z595,Z595⟩,⟨(R u32 Z1426 32),Z5158,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),Z6534,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3509,Z7491,Z3509,Z3509⟩⟩,⟨⟨Z748,Z4540,Z748,Z748⟩,⟨(R u32 Z1637 32),Z5551,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2477 112),Z6796,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3708,(R (R Z7645 u85 85) u105 105),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4032,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1038,Z4753,Z1038,Z1038⟩,⟨(R Z1923 u117 117),Z6138,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3052,Z7082,Z3052,Z3052⟩⟩,⟨⟨Z471,Z4196,Z471,Z471⟩,⟨(R u96 Z1238 96),Z4929,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6405 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3380,(R Z7309 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4384,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1477,Z5214,Z1477,Z1477⟩,⟨(R u48 Z2351 48),Z6585,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3560,(R Z7518 u89 89),Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4586,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5954,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2648,(R Z6823 u85 85),Z2648,Z2648⟩,⟨Z3793,(R (R Z7698 u89 89) u105 105),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3862,(R Z7797 u105 105),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z931 u114 114),(R Z4644 u126 126),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1770,Z6008,Z1770,Z1770⟩,⟨Z2787,Z6897,Z2787,Z2787⟩⟩,⟨⟨Z310,Z4082,Z310,Z310⟩,⟨(R u118 Z1141 118),Z4778,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1970 118),Z6220,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R (R Z3180 u54 54) u58 58) u61 61),(R (R Z7121 u89 89) u105 105),(R (R (R Z3180 u54 54) u58 58) u61 61),(R (R (R Z3180 u54 54) u58 58) u61 61)⟩⟩,⟨⟨Z518,Z4242,Z518,Z518⟩,⟨Z1350,Z5069,Z1350,Z1350⟩,⟨Z2207,(R (R Z6450 u85 85) u89 89),Z2207,Z2207⟩,⟨Z3439,(R Z7347 u89 89),Z3439,Z3439⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨(R u96 Z1547 96),(R Z5266 u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),Z6725,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3635,(R Z7579 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,⟨Z991,Z4690,Z991,Z991⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z6975 u85 85) u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4132,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1180,Z4859,Z1180,Z1180⟩,⟨Z2022,Z6309,Z2022,Z2022⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7202,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z560 u67 67),Z4288,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1403,Z5111,Z1403,Z1403⟩,⟨(R u48 Z2259 48),(R Z6493 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3489,(R Z7436 u89 89),Z3489,Z3489⟩⟩,⟨⟨Z717,Z4492,Z717,Z717⟩,⟨(R u96 Z1601 96),Z5393,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2458 48),Z6766,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3666,Z7608,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4000,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,Z4734,Z1023,Z1023⟩,⟨Z1870,Z6120,Z1870,Z1870⟩,⟨(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u126 126),(R Z7018 u105 105),(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u126 126),(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u126 126)⟩⟩,⟨⟨Z389,Z4170,Z389,Z389⟩,⟨(R u32 Z1209 32),Z4916,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6368,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3333,(R Z7250 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z612,Z4344,Z612,Z612⟩,⟨(R u96 Z1440 96),(R Z5192 u126 126),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2310,(R Z6541 u105 105),Z2310,Z2310⟩,⟨Z3519,Z7497,Z3519,Z3519⟩⟩,⟨⟨Z763,Z4558,Z763,Z763⟩,⟨(R u96 Z1644 96),(R Z5670 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),Z6800,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3719,(R Z7656 u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z277,(R Z4042 u126 126),Z277,Z277⟩,⟨Z1044,Z4759,Z1044,Z1044⟩,⟨Z1931,(R Z6143 u105 105),Z1931,Z1931⟩,⟨(R Z3078 u58 58),Z7091,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z477,Z4204,Z477,Z477⟩,⟨(R u96 Z1245 96),Z4937,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩,⟨⟨Z648,Z4392,Z648,Z648⟩,⟨(R Z1489 u61 61),Z5218,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2361 48),(R Z6602 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3572,Z7527,Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4596,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6832 u89 89) u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3821,(R Z7706 u89 89),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6033,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2807,Z6907,Z2807,Z2807⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4098,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1151,Z4785,Z1151,Z1151⟩,⟨Z1989,Z6253,Z1989,Z1989⟩,⟨Z3211,(R Z7130 u105 105),Z3211,Z3211⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4254,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1354 u89 89),Z5074,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u123 Z2225 123),(R Z6456 u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3452,(R Z7363 u105 105),Z3452,Z3452⟩⟩,⟨⟨Z694,Z4450,Z694,Z694⟩,⟨(R u96 Z1559 96),Z5277,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R Z6736 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3644,(R Z7584 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3976,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1002,Z4698,Z1002,Z1002⟩,⟨Z1847,(R Z6076 u105 105),Z1847,Z1847⟩,⟨(R Z2866 u54 54),(R (R Z6985 u89 89) u105 105),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z352 u67 67),Z4140,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1192,Z4904,Z1192,Z1192⟩,⟨Z2026,(R Z6321 u105 105),Z2026,Z2026⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7216 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z565,Z4296,Z565,Z565⟩,⟨(R Z1407 u89 89),Z5132,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2273 112),(R Z6501 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3496,(R Z7446 u105 105),Z3496,Z3496⟩⟩,⟨⟨Z721,(R Z4506 u126 126),Z721,Z721⟩,⟨(R u96 Z1605 96),Z5464,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2467 48),Z6771,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3675,(R (R Z7633 u85 85) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z247,Z4010,Z247,Z247⟩,⟨Z1028,Z4738,Z1028,Z1028⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6126 u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u123 Z3031 123),Z7055,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z403,Z4178,Z403,Z403⟩,⟨(R u32 Z1216 32),Z4920,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z6373 u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3341,Z7261,Z3341,Z3341⟩⟩,⟨⟨Z618,Z4354,Z618,Z618⟩,⟨(R u96 Z1450 96),Z5196,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u125 Z2331 125),Z6556,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3525,(R Z7504 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z767,Z4566,Z767,Z767⟩,⟨(R u96 Z1648 96),(R Z5707 u126 126),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),Z6809,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3756,(R (R Z7667 u85 85) u105 105),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z287,Z4052,Z287,Z287⟩,⟨Z1095,Z4763,Z1095,Z1095⟩,⟨(R u118 Z1953 118),Z6156,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u123 Z3086 123),Z7099,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z486,Z4214,Z486,Z486⟩,⟨(R u57 Z1261 57),Z4957,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R Z2159 u58 58),Z6416,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3395,Z7324,Z3395,Z3395⟩⟩,⟨⟨Z653,Z4402,Z653,Z653⟩,⟨(R (R Z1513 u85 85) u89 89),Z5227,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2375 112),Z6614,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3595,Z7542,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4610,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1727,(R Z5986 u89 89),Z1727,Z1727⟩,⟨Z2674,Z6840,Z2674,Z2674⟩,⟨Z3826,(R Z7719 u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4670,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6041,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2821,(R Z6925 u105 105),Z2821,Z2821⟩⟩,⟨⟨Z330,Z4106,Z330,Z330⟩,⟨Z1160,Z4804,Z1160,Z1160⟩,⟨Z1996,(R Z6265 u105 105),Z1996,Z1996⟩,⟨(R u125 (R u123 Z3249 123) 125),Z7139,(R u125 (R u123 Z3249 123) 125),(R u125 (R u123 Z3249 123) 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4266,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1371,Z5092,Z1371,Z1371⟩,⟨(R Z2237 u105 105),(R Z6464 u85 85),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3458,(R Z7377 u105 105),Z3458,Z3458⟩⟩,⟨⟨Z703,Z4466,Z703,Z703⟩,⟨(R u32 Z1575 32),(R Z5312 u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z6741 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3651,Z7591,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,⟨Z1014,(R Z4716 u126 126),Z1014,Z1014⟩,⟨Z1860,Z6088,Z1860,Z1860⟩,⟨(R u118 Z2878 118),Z6993,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z377,Z4154,Z377,Z377⟩,⟨(R Z1196 u85 85),Z4908,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨Z3321,(R (R Z7231 u85 85) u105 105),Z3321,Z3321⟩⟩,⟨⟨Z590,(R Z4306 u126 126),Z590,Z590⟩,⟨(R u32 Z1419 32),Z5142,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R (R Z6505 u89 89) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3503,(R Z7468 u105 105),Z3503,Z3503⟩⟩,⟨⟨Z738,Z4522,Z738,Z738⟩,⟨(R u32 Z1630 32),Z5543,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2473 112),Z6787,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3688,(R (R Z7637 u85 85) u89 89),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z263,Z4020,Z263,Z263⟩,⟨Z1034,Z4746,Z1034,Z1034⟩,⟨Z1906,Z6133,Z1906,Z1906⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),Z7060,(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 Z1229 96),Z4924,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),Z6386,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3359,(R Z7274 u105 105),Z3359,Z3359⟩⟩,⟨⟨Z634,Z4366,Z634,Z634⟩,⟨(R u96 Z1457 96),Z5209,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2343 u105 105),(R Z6574 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3540,(R Z7513 u89 89),Z3540,Z3540⟩⟩,⟨⟨Z773,Z4576,Z773,Z773⟩,⟨(R u96 Z1652 96),(R Z5800 u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2628,Z6814,Z2628,Z2628⟩,⟨Z3761,(R (R Z7690 u89 89) u105 105),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4062,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1119 u54 54),Z4769,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1958 118),(R Z6189 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u122 Z3093 122),(R (R Z7107 u85 85) u89 89),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z498,Z4222,Z498,Z498⟩,⟨Z1312,Z5058,Z1312,Z1312⟩,⟨(R u122 Z2178 122),Z6420,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3424,(R (R Z7332 u85 85) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z658,Z4410,Z658,Z658⟩,⟨(R u32 Z1523 32),Z5239,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),Z6660,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3615,(R (R Z7567 u85 85) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z895,Z4622,Z895,Z895⟩,⟨(R (R Z1736 u33 33) u50 50),Z5996,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6850,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3830,(R Z7741 u105 105),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R Z7776 u105 105),(R u65 Z30 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z4636,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u114 114),Z6005,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6870,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z300,Z4074,Z300,Z300⟩,⟨Z1138,Z4775,Z1138,Z1138⟩,⟨(R u118 Z1966 118),Z6202,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R u125 (R (R Z3156 u117 117) u121 121) 125) u126 126),(R Z7118 u89 89),(R (R u125 (R (R Z3156 u117 117) u121 121) 125) u126 126),(R (R u125 (R (R Z3156 u117 117) u121 121) 125) u126 126)⟩⟩,⟨⟨(R Z509 u66 66),Z4234,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1347,Z5065,Z1347,Z1347⟩,⟨(R Z2184 u105 105),Z6434,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3432,(R Z7343 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z666,Z4430,Z666,Z666⟩,⟨(R u32 Z1534 32),Z5258,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),Z6721,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3620,(R Z7572 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R (R Z988 u67 67) u115 115),Z4682,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1821,(R Z6058 u89 89),Z1821,Z1821⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6964 u105 105),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z341,Z4124,Z341,Z341⟩,⟨Z1166,Z4817,Z1166,Z1166⟩,⟨Z2015,Z6298,Z2015,Z2015⟩,⟨(R u123 Z3255 123),(R Z7154 u105 105),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z550,Z4282,Z550,Z550⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨(R u48 Z2249 48),(R Z6472 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3465,(R (R Z7423 u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z714,Z4486,Z714,Z714⟩,⟨(R u32 Z1582 32),Z5357,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2436 112),Z6754,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3661,Z7601,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3994,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1019,(R Z4730 u126 126),Z1019,Z1019⟩,⟨Z1867,Z6113,Z1867,Z1867⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7010,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z383,Z4164,Z383,Z383⟩,⟨Z1201,Z4913,Z1201,Z1201⟩,⟨(R u48 Z2041 48),Z6361,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3327,(R (R Z7241 u89 89) u105 105),Z3327,Z3327⟩⟩,⟨⟨Z600,Z4326,Z600,Z600⟩,⟨(R u32 Z1430 32),(R Z5163 u126 126),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2292,Z6536,Z2292,Z2292⟩,⟨Z3510,Z7493,Z3510,Z3510⟩⟩,⟨⟨Z749,(R Z4546 u126 126),Z749,Z749⟩,⟨(R u32 Z1639 32),Z5571,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2478 112),Z6797,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3710,(R Z7648 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4034,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1039,Z4754,Z1039,Z1039⟩,⟨Z1924,Z6140,Z1924,Z1924⟩,⟨(R (R Z3073 u58 58) u59 59),(R Z7084 u89 89),(R (R Z3073 u58 58) u59 59),(R (R Z3073 u58 58) u59 59)⟩⟩,⟨⟨Z472,Z4198,Z472,Z472⟩,⟨(R u96 Z1241 96),Z4932,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6406 u89 89),Z2084,Z2084⟩,⟨Z3384,Z7311,Z3384,Z3384⟩⟩,⟨⟨Z645,Z4386,Z645,Z645⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨(R u48 Z2352 48),Z6586,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3563,Z7523,Z3563,Z3563⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4588,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5958,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6829 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3794,(R Z7699 u89 89),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3863,(R Z7799 u105 105),(R u1 Z36 1)⟩,⟨(R (R Z932 u66 66) u114 114),Z4646,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6014,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2795,Z6904,Z2795,Z2795⟩⟩,⟨⟨Z320,Z4084,Z320,Z320⟩,⟨(R Z1142 u85 85),Z4779,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1972,Z6237,Z1972,Z1972⟩,⟨(R (R Z3181 u58 58) u61 61),(R Z7122 u89 89),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z519,(R Z4246 u126 126),Z519,Z519⟩,⟨(R u122 Z1351 122),Z5070,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R Z2212 u59 59),(R (R Z6451 u85 85) u89 89),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3445,(R Z7349 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z670,Z4440,Z670,Z670⟩,⟨(R u96 Z1548 96),Z5269,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),Z6732,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3639,(R Z7580 u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3885,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z992,Z4692,Z992,Z992⟩,⟨Z1843,Z6072,Z1843,Z1843⟩,⟨Z2840,(R Z6982 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z348 u67 67),Z4134,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1181,Z4860,Z1181,Z1181⟩,⟨Z2023,Z6313,Z2023,Z2023⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7203 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z562 u67 67),Z4290,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u123 Z1404 123),(R Z5113 u126 126),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2260 48),(R Z6494 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3491,(R (R Z7437 u89 89) u105 105),Z3491,Z3491⟩⟩,⟨⟨Z718,Z4494,Z718,Z718⟩,⟨(R u96 Z1602 96),Z5394,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2460 48),(R Z6768 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3668,(R Z7612 u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4002,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1024,Z4735,Z1024,Z1024⟩,⟨Z1871,(R Z6122 u85 85),Z1871,Z1871⟩,⟨(R (R u122 (R Z2995 u121 121) 122) u126 126),Z7044,(R (R u122 (R Z2995 u121 121) 122) u126 126),(R (R u122 (R Z2995 u121 121) 122) u126 126)⟩⟩,⟨⟨Z391,Z4172,Z391,Z391⟩,⟨(R u32 Z1210 32),Z4917,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6369,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3335,Z7257,Z3335,Z3335⟩⟩,⟨⟨Z614,Z4346,Z614,Z614⟩,⟨(R u96 Z1444 96),Z5193,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,(R Z6542 u105 105),Z2313,Z2313⟩,⟨Z3521,(R (R Z7501 u85 85) u89 89),Z3521,Z3521⟩⟩,⟨⟨Z764,Z4560,Z764,Z764⟩,⟨(R u96 Z1645 96),(R Z5685 u126 126),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),Z6802,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3733,(R (R Z7660 u85 85) u105 105),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z281,(R Z4044 u126 126),Z281,Z281⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4760,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1948 u54 54),Z6146,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z7096 u89 89),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨(R u96 Z1247 96),Z4938,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6412,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3392,Z7316,Z3392,Z3392⟩⟩,⟨⟨Z650,Z4396,Z650,Z650⟩,⟨(R Z1490 u61 61),Z5223,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u48 Z2362 48),(R Z6604 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3575,(R Z7532 u105 105),Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4600,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5977,Z1712,Z1712⟩,⟨Z2671,(R Z6833 u89 89),Z2671,Z2671⟩,⟨Z3823,(R Z7708 u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z4660,Z941,Z941⟩,⟨Z1796,Z6034,Z1796,Z1796⟩,⟨(R (R Z2810 u51 51) u53 53),Z6909,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4100,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1154,Z4794,Z1154,Z1154⟩,⟨Z1990,Z6257,Z1990,Z1990⟩,⟨(R (R Z3234 u59 59) u61 61),Z7131,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4258,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1360,Z5080,Z1360,Z1360⟩,⟨Z2233,(R Z6458 u85 85),Z2233,Z2233⟩,⟨Z3454,Z7364,Z3454,Z3454⟩⟩,⟨⟨Z695,Z4454,Z695,Z695⟩,⟨Z1572,Z5286,Z1572,Z1572⟩,⟨(R u112 Z2428 112),(R Z6737 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3645,Z7588,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,⟨Z1004,(R Z4702 u126 126),Z1004,Z1004⟩,⟨Z1848,Z6078,Z1848,Z1848⟩,⟨(R u118 Z2867 118),(R Z6986 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,⟨Z1193,Z4905,Z1193,Z1193⟩,⟨Z2027,(R Z6322 u105 105),Z2027,Z2027⟩,⟨Z3317,Z7217,Z3317,Z3317⟩⟩,⟨⟨Z567,Z4298,Z567,Z567⟩,⟨Z1413,(R Z5136 u126 126),Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R Z6502 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3498,(R Z7454 u105 105),Z3498,Z3498⟩⟩,⟨⟨Z723,Z4514,Z723,Z723⟩,⟨(R u96 Z1606 96),Z5473,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2469 48),Z6773,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3677,(R (R Z7634 u85 85) u89 89),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z258,Z4012,Z258,Z258⟩,⟨Z1029,Z4740,Z1029,Z1029⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6129,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u123 Z3032 123),(R Z7056 u85 85),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z404,(R Z4182 u126 126),Z404,Z404⟩,⟨(R u32 Z1218 32),Z4921,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6374 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3351,(R Z7265 u105 105),Z3351,Z3351⟩⟩,⟨⟨Z621,Z4358,Z621,Z621⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u125 Z2335 125),Z6569,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3528,(R (R Z7505 u85 85) u105 105),Z3528,Z3528⟩⟩,⟨⟨Z770,Z4568,Z770,Z770⟩,⟨(R u96 Z1649 96),Z5764,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),Z6810,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3758,(R (R Z7669 u85 85) u105 105),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,⟨Z1096,Z4764,Z1096,Z1096⟩,⟨Z1954,Z6174,Z1954,Z1954⟩,⟨(R u123 Z3087 123),(R Z7100 u105 105),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z489,Z4216,Z489,Z489⟩,⟨(R u57 Z1267 57),Z4971,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R Z2162 u58 58),Z6417,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3397,(R Z7325 u105 105),Z3397,Z3397⟩⟩,⟨⟨Z654,Z4404,Z654,Z654⟩,⟨Z1519,Z5228,Z1519,Z1519⟩,⟨(R u112 Z2376 112),Z6616,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3596,(R Z7546 u105 105),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4614 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,Z5990,Z1730,Z1730⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6841 u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3827,Z7733,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z967,Z4672,Z967,Z967⟩,⟨(R (R Z1817 u67 67) u115 115),Z6042,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2822,(R Z6947 u85 85),Z2822,Z2822⟩⟩,⟨⟨Z334,Z4110,Z334,Z334⟩,⟨Z1161,Z4805,Z1161,Z1161⟩,⟨Z2002,(R Z6266 u105 105),Z2002,Z2002⟩,⟨(R u125 (R u123 Z3250 123) 125),Z7141,(R u125 (R u123 Z3250 123) 125),(R u125 (R u123 Z3250 123) 125)⟩⟩,⟨⟨Z541,Z4270,Z541,Z541⟩,⟨Z1374,Z5094,Z1374,Z1374⟩,⟨Z2242,(R (R Z6465 u85 85) u105 105),Z2242,Z2242⟩,⟨Z3460,(R Z7400 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z704,Z4474,Z704,Z704⟩,⟨(R u32 Z1577 32),Z5330,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),Z6742,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3653,Z7593,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3986,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1015,Z4718,Z1015,Z1015⟩,⟨Z1863,Z6105,Z1863,Z1863⟩,⟨(R u118 Z2879 118),(R Z6994 u105 105),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z378,Z4156,Z378,Z378⟩,⟨(R Z1197 u85 85),Z4909,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6354 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3322,(R Z7232 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z591,(R Z4308 u126 126),Z591,Z591⟩,⟨(R u32 Z1420 32),Z5144,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z6510 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3505,(R Z7470 u105 105),Z3505,Z3505⟩⟩,⟨⟨Z745,Z4530,Z745,Z745⟩,⟨(R u32 Z1632 32),Z5547,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2474 112),Z6793,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3699,(R (R Z7639 u85 85) u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z265,Z4024,Z265,Z265⟩,⟨Z1035,(R Z4749 u126 126),Z1035,Z1035⟩,⟨Z1919,Z6134,Z1919,Z1919⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z7062,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨(R u65 Z443 65),Z4190,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),Z6388,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3372,Z7279,Z3372,Z3372⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4370,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5211,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2348,Z6577,Z2348,Z2348⟩,⟨Z3543,(R Z7514 u89 89),Z3543,Z3543⟩⟩,⟨⟨Z774,Z4578,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5832,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2645,(R (R Z6818 u85 85) u89 89),Z2645,Z2645⟩,⟨Z3762,(R Z7691 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4064,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1121 u54 54),Z4770,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1959,(R Z6190 u89 89),Z1959,Z1959⟩,⟨(R u125 Z3147 125),(R Z7108 u85 85),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z501,Z4226,Z501,Z501⟩,⟨Z1315,Z5059,Z1315,Z1315⟩,⟨(R u122 Z2179 122),(R Z6422 u105 105),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3425,(R Z7333 u85 85),Z3425,Z3425⟩⟩,⟨⟨Z659,(R Z4414 u126 126),Z659,Z659⟩,⟨(R u32 Z1530 32),Z5248,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),Z6714,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3616,(R Z7568 u85 85),Z3616,Z3616⟩⟩,⟨⟨Z897,Z4624,Z897,Z897⟩,⟨(R (R Z1737 u33 33) u50 50),Z5998,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2680 u114 114),(R Z6856 u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3831,(R Z7748 u105 105),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30304 ok30304)
