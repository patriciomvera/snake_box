import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31941 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 855780697969049742) (lf 9076473701182937939980) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 137455329034356) (lf 114912858300615) (lf 114912858300615)) (lf 132507057660081)) (node (node (lf 112710479093893) (lf 954855485616971816) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 134149814779916) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 9002956971651933814852) (lf 1761367) (lf 1761367)) (lf 13872496543863466033208)) (node (node (lf 100615582834835) (lf 7822230214356251344912) (lf 100615582834835) (lf 100615582834835)) (node (lf 1728707) (lf 9076707889463073259534) (lf 1728707) (lf 1728707)) (node (lf 999920078253867210) (lf 9003074085033454960744) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 819750800968704134) (lf 90169080578056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906181) (lf 135249997512726) (lf 128107668906181) (lf 128107668906181)) (lf 16443547845) (lf 3539277))) (node (node (node (lf 882795696314450053) (lf 981863889644314640) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8855234388183685070992) (lf 7453223273088327909388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 8560199067492894195748) (lf 7583965261) (lf 7583965261)) (lf 2007157)) (node (node (lf 43433863536651) (lf 963865983540813870) (lf 43433863536651) (lf 43433863536651)) (node (lf 4094074925) (lf 91268994875406) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 8707773038774536716358) (lf 135804250415303) (lf 135804250415303)) (lf 69827377979483)) (node (node (lf 119307280507017) (lf 7822194192156302082076) (lf 119307280507017) (lf 119307280507017)) (node (lf 7822338331541218279556) (lf 135249460641806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 14832853149) (lf 3293461)) (node (node (lf 97318121824393) (lf 7453232278088559411208) (lf 97318121824393) (lf 97318121824393)) (node (lf 50032947060747) (lf 127554489745446) (lf 50032947060747) (lf 50032947060747)) (lf 1621361844068098088) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 1080947480969371672) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 8560172032700990390284) (lf 1482805) (lf 1482805)) (node (lf 12470404365078758056002) (lf 108862791794726) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 139104664330421)) (node (node (lf 10035389090457605750792) (lf 1080973869248479299) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8523341883) (lf 8560027918612425900046) (lf 8523341883) (lf 8523341883)) (node (lf 9076798002144061472918) (lf 135253218738246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675216444)) (node (node (lf 52228882882575) (lf 9298276000423524368428) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023109831) (lf 8560027923010472411158) (lf 127008023109831) (lf 127008023109831)) (lf 17114587355) (lf 3260711)) (node (node (lf 8560118009301034123400) (lf 8707773004689676255240) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 115462009143366) (lf 42336231399437) (lf 42336231399437)) (lf 8255283307) (lf 3309929))) (node (node (node (lf 5033271307) (lf 819741998096760862) (lf 5033271307) (lf 5033271307)) (node (lf 101717107859607) (lf 111060070252556) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 8560181070686570725444) (lf 64327135158341) (lf 64327135158341)) (lf 1684415537855774774)) (node (node (lf 14161207443) (lf 1080980466318344259) (lf 14161207443) (lf 14161207443)) (node (lf 1441185969646010416) (lf 8560172033800502018062) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 14564368537) (lf 134153975529546) (lf 14564368537) (lf 14564368537)) (lf 140204578889919)) (node (node (lf 125905692598437) (lf 9076428662987640897544) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 8560199059796312801302) (lf 57729796874309) (lf 57729796874309)) (lf 876611) (lf 3260743)) (node (node (lf 15906218149) (lf 137448081276936) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 134154512400466) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 702640711203520528) (lf 1204357) (lf 1204357)) (node (lf 7583703081) (lf 107761535320076) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 91270471270436) (lf 113813078204559) (lf 113813078204559)) (lf 132506722107568)) (node (node (lf 918820095555379332) (lf 1134999473396146216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524441) (lf 9224479999337111142412) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 9003056050843736145988) (lf 65426781003847) (lf 65426781003847)) (lf 136905775456441)) (node (node (lf 6715326495144419672198) (lf 6346382606463792283672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1459212463588810818) (lf 115458251046926) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1126021967331868874) (lf 137455329034356) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3293449)) (node (node (lf 1035927981531652230) (lf 111059801817096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906121) (lf 108862657576996) (lf 128107668906121) (lf 128107668906121)) (lf 16577798375) (lf 3195219))) (node (node (node (lf 13355786375) (lf 1143993478645571600) (lf 13355786375) (lf 13355786375)) (node (lf 12550840467) (lf 7231871351402665394188) (lf 12550840467) (lf 12550840467)) (node (lf 14027448525) (lf 9076707901557701165092) (lf 14027448525) (lf 14027448525)) (lf 68727329169461)) (node (node (lf 96217938927759) (lf 1135002771931029550) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107757) (lf 115458251046926) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 9224281872839343685702) (lf 122609976631447) (lf 122609976631447)) (lf 13946306040904549089338)) (node (node (lf 118759605084310) (lf 7822230222052832739358) (lf 118759605084310) (lf 118759605084310)) (node (lf 1630279) (lf 91269531746326) (lf 1630279) (lf 1630279)) (lf 16980353229) (lf 3277079)) (node (node (lf 128104447402121) (lf 7305793433487435923464) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979607051) (lf 135251071254566) (lf 58829979607051) (lf 58829979607051)) (lf 136904835915977) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 711654507528044572) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416622757) (lf 9076680866765797359628) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 111061815083046) (lf 120410953392339) (lf 120410953392339)) (lf 9298276040563618382004)) (node (node (lf 97316511015049) (lf 954875276826345507) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228243487) (lf 9076536752677232869390) (lf 4228243487) (lf 4228243487)) (node (lf 5973401673) (lf 8707809069770579001418) (lf 5973401673) (lf 5973401673)) (lf 139105067245789)) (node (node (lf 122058542669974) (lf 9298113875234985246772) (lf 122058542669974) (lf 122058542669974)) (node (lf 8486466157489772093634) (lf 7305793441184017317910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 14967038111) (lf 3350935)) (node (node (lf 12483674284) (lf 9224281838754483224584) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114947140) (lf 134153707094086) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 24740957888523) (lf 954849988058832926) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282290327) (lf 8707809035685718540300) (lf 12282290327) (lf 12282290327)) (node (lf 119311307530437) (lf 9076689904751377694788) (lf 119311307530437) (lf 119311307530437)) (lf 140204310323415)) (node (node (lf 5704687641) (lf 981902372551442467) (lf 5704687641) (lf 5704687641)) (node (lf 1548473) (lf 7453376396575170412558) (lf 1548473) (lf 1548473)) (node (lf 9150562459341049888920) (lf 9224480033421971603530) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3162371)) (node (node (lf 1026919682631073957) (lf 7453124191697502322696) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877768) (lf 9076707893861119770646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1990885) (lf 3457353)) (node (node (lf 97318390243469) (lf 8707502790911056789516) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1900648) (lf 130305886822541) (lf 130305886822541)) (lf 1135039063399366828) (lf 3309943)))) (node (node (node (node (lf 1597587) (lf 783705504496336912) (lf 1597587) (lf 1597587)) (node (lf 11879702673) (lf 127552744914956) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 8560172045895129923620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443662547)) (node (node (lf 1171471) (lf 927836086473351212) (lf 1171471) (lf 1171471)) (node (lf 1548475) (lf 7453160223793056235534) (lf 1548475) (lf 1548475)) (node (lf 65427317907479) (lf 9076861041537218084932) (lf 65427317907479) (lf 65427317907479)) (lf 136905641107641)) (node (node (lf 7896026205551489900678) (lf 6715371531134182948888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 112713432342661) (lf 9003056021156922195982) (lf 112713432342661) (lf 112713432342661)) (lf 6241820749) (lf 3326221)) (node (node (lf 22542605918217) (lf 1114120) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 129753378816036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577781927) (lf 3342675))) (node (node (node (lf 11208417415) (lf 774702703288090648) (lf 11208417415) (lf 11208417415)) (node (lf 16308986039) (lf 8707610877302113878028) (lf 16308986039) (lf 16308986039)) (node (lf 14027432137) (lf 127554355527716) (lf 14027432137) (lf 14027432137)) (lf 1675407238955171892)) (node (node (lf 783713206245908614) (lf 900819985864613942) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685107357) (lf 134149948997646) (lf 12685107357) (lf 12685107357)) (node (lf 135804653068487) (lf 9002956972751445442630) (lf 135804653068487) (lf 135804653068487)) (lf 1144052860663513306)) (node (node (lf 4093878285) (lf 9150548923247225389096) (lf 4093878285) (lf 4093878285)) (node (lf 1468220762355195970) (lf 115458787917846) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 6376087631) (lf 3195173)) (node (node (lf 128105521160357) (lf 8707745983091911983112) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291233317385788735498) (lf 115461874925636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132506789159081) (lf 3195235))) (node (node (node (lf 110512261243017) (lf 900805692213452828) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443154597) (lf 8560181039900245147660) (lf 16443154597) (lf 16443154597)) (node (lf 133605361377491) (lf 127554489745446) (lf 133605361377491) (lf 133605361377491)) (lf 2023543)) (node (node (lf 114908697043081) (lf 954876376337989699) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325087) (lf 7748380186566983991310) (lf 12819325087) (lf 12819325087)) (node (lf 8120901657) (lf 9224317903835385970762) (lf 8120901657) (lf 8120901657)) (lf 1139548161054703804)) (node (node (lf 319523) (lf 76974940848136) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 107762206408726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1585318752055656528) (lf 3178821)) (node (node (lf 1417261) (lf 9002956938666584981512) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 127556905664586) (lf 130306155323595) (lf 130306155323595)) (lf 68727060930605) (lf 3506545))) (node (node (node (lf 42334217707533) (lf 1134993975838007326) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968320663) (lf 9224317869750525509644) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 8707773037675025088580) (lf 134704470319301) (lf 134704470319301)) (lf 9372063017957968363702)) (node (node (lf 1237015) (lf 1135026961187029059) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 108861181181966) (lf 1597507) (lf 1597507)) (node (lf 121510733439179) (lf 9224416987425234813010) (lf 121510733439179) (lf 121510733439179)) (lf 3227907)) (node (node (lf 1368103) (lf 9002650693891923230728) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 115458787917846) (lf 110514274869385) (lf 110514274869385)) (lf 133056343867586) (lf 3244363)) (node (node (lf 130303739076749) (lf 7231799293808627335180) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1933420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974385) (lf 3506553)))) (node (node (node (node (lf 13221568645) (lf 927820693310562320) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 135249326424076) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 7748524313849688014884) (lf 5436465229) (lf 5436465229)) (lf 2023667)) (node (node (lf 43432789811215) (lf 1135001672419401772) (lf 43432789811215) (lf 43432789811215)) (node (lf 16845889723) (lf 9002686725987477143566) (lf 16845889723) (lf 16845889723)) (node (lf 103367511432038939215151126) (lf 137452107808836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531562716496056)) (node (node (lf 5972893719) (lf 7822194189957278826520) (lf 5972893719) (lf 5972893719)) (node (lf 125908377247941) (lf 9003074035555431710734) (lf 125908377247941) (lf 125908377247941)) (lf 8389369885) (lf 3490065)) (node (node (lf 97318121824421) (lf 7231862342004387381256) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033081294923) (lf 137449960325156) (lf 50033081294923) (lf 50033081294923)) (lf 66528037642313) (lf 3539287))) (node (node (node (lf 1122313) (lf 918817891968114712) (lf 1122313) (lf 1122313)) (node (lf 133053390700724) (lf 9224119711366920847372) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027399313) (lf 8560172046994641551398) (lf 14027399313) (lf 14027399313)) (lf 136905641205973)) (node (node (lf 927837191354310790) (lf 927851479636181059) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16980091061) (lf 7231862345302922264590) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 9224416980828165046342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144052310303523002)) (node (node (lf 14765490333) (lf 9297969755648862617644) (lf 14765490333) (lf 14765490333)) (node (lf 113812943986823) (lf 134150485868566) (lf 113812943986823) (lf 113812943986823)) (lf 8523604047) (lf 3326245)) (node (node (lf 6789194545579406164104) (lf 7453376393276635529224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119860459299010) (lf 134153572876356) (lf 119860459299010) (lf 119860459299010)) (lf 8855486620552901755048) (lf 3342691))) (node (node (node (lf 7379454317793297612932) (lf 1116978477548462108) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 65424633159703) (lf 9076689873965052117004) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 137450094542886) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975031351)) (node (node (lf 936845489248256140) (lf 1135020364117164099) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 17114325175) (lf 9002758783581515202574) (lf 17114325175) (lf 17114325175)) (node (lf 16711885015) (lf 9076843030437243453514) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 1315079681179164706) (lf 7453115184498247565320) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 57729259987013) (lf 7453376400973216923670) (lf 57729259987013) (lf 57729259987013)) (lf 1810649) (lf 3293509)) (node (node (lf 11879686285) (lf 129751499767816) (lf 11879686285) (lf 11879686285)) (node (lf 112713566560397) (lf 135253487173706) (lf 112713566560397) (lf 112713566560397)) (lf 13429788193594314407980) (lf 3277173))) (node (node (node (lf 112709673787525) (lf 819747495654899752) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639513) (lf 9076842996352382992396) (lf 8120639513) (lf 8120639513)) (node (lf 1098999269854716114) (lf 9224281871739832057924) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9372058511608756486326)) (node (node (lf 47832447049751) (lf 1135043453861691459) (lf 47832447049751) (lf 47832447049751)) (node (lf 680003) (lf 8560199055398266290190) (lf 680003) (lf 680003)) (node (lf 138003676356819) (lf 135254024044626) (lf 138003676356819) (lf 138003676356819)) (lf 3318163)) (node (node (lf 100617059377319) (lf 7453160220494521352200) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 9003056025554968707094) (lf 119310502125705) (lf 119310502125705)) (lf 15638241445) (lf 3391821)) (node (node (lf 11879702671) (lf 8559964867118130970636) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 1998964) (lf 1695823) (lf 1695823)) (lf 1657386792259289136) (lf 3277179))))) (node (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 3288719405) (lf 9224047653772882788364) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 137455463252086) (lf 114912858300559) (lf 114912858300559)) (lf 132506990739664)) (node (node (lf 112711552835717) (lf 1080956277062393896) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622761) (lf 135249326424076) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587159) (lf 9224317900536851087428) (lf 48934106587159) (lf 48934106587159)) (lf 13872496543862660726840)) (node (node (lf 118207768879251) (lf 7822320286348798918672) (lf 118207768879251) (lf 118207768879251)) (node (lf 1613893) (lf 9224281842053018107918) (lf 1613893) (lf 1613893)) (node (lf 1126021967399051474) (lf 135255500439656) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3547567)) (node (node (lf 1035927981531660455) (lf 91268592222216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502109321) (lf 137449020801046) (lf 119310502109321) (lf 119310502109321)) (lf 16443547813) (lf 3440975))) (node (node (node (lf 9597689991) (lf 1080943082922860560) (lf 9597689991) (lf 9597689991)) (node (lf 12550856885) (lf 7748371178268217606156) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 8707773020082839044132) (lf 7583965257) (lf 7583965257)) (lf 68727597867093)) (node (node (lf 43433863667727) (lf 981880382318731310) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 107761669537806) (lf 4094074909) (lf 4094074909)) (node (lf 119311441649815) (lf 111063962566726) (lf 119311441649815) (lf 119311441649815)) (lf 68727732002907)) (node (node (lf 119309428007049) (lf 6715371534432717832222) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412634141899923931268) (lf 137448483930126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 14832804045) (lf 3326229)) (node (node (lf 128104984289447) (lf 7748380183268449107976) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829040082955) (lf 129753513033766) (lf 58829040082955) (lf 58829040082955)) (lf 1621357445551554600) (lf 3408225))) (node (node (node (lf 1188972293469110281) (lf 1116976278525206552) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 64325255864357) (lf 8707745985290935238668) (lf 64325255864357) (lf 64325255864357)) (node (lf 1522263958689046594) (lf 7748542329347709157414) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 134705544077493)) (node (node (lf 79724190736521) (lf 1117002666804314179) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309039) (lf 8707601871202370748430) (lf 4228309039) (lf 4228309039)) (node (lf 9076798001593970114710) (lf 137452242026566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050138345532)) (node (node (lf 105014031999119) (lf 7822239241346715402292) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393151111) (lf 90170020102166) (lf 118211393151111) (lf 118211393151111)) (lf 14967070879) (lf 3309863)) (node (node (lf 8560118009301034107016) (lf 111059801817096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710733) (lf 127556637229126) (lf 59928551710733) (lf 59928551710733)) (lf 7315742795) (lf 3342697))) (node (node (node (lf 5033287691) (lf 900806791725080606) (lf 5033287691) (lf 5033287691)) (node (lf 12819292327) (lf 9002920912068589207564) (lf 12819292327) (lf 12819292327)) (node (lf 5704933445) (lf 8707755023276515573828) (lf 5704933445) (lf 5704933445)) (lf 136905775538391)) (node (node (lf 1728659) (lf 1117009263874179139) (lf 1728659) (lf 1728659)) (node (lf 1564861) (lf 8707745986390446866446) (lf 1564861) (lf 1564861)) (node (lf 16711885001) (lf 135253487173706) (lf 16711885001) (lf 16711885001)) (lf 140204511772894)) (node (node (lf 99517413499013) (lf 5534662808028219293704) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 8707773012386257649686) (lf 57729259970569) (lf 57729259970569)) (lf 876579) (lf 3293511)) (node (node (lf 12684992653) (lf 9224479997138087886856) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 135254024044626) (lf 114912724033677) (lf 114912724033677)) (lf 130307497500845) (lf 3228023)))) (node (node (node (node (lf 1597573) (lf 711647910458277904) (lf 1597573) (lf 1597573)) (node (lf 7583703057) (lf 108861046964236) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 9002758795676143108132) (lf 122609439694991) (lf 122609439694991)) (lf 1085497268139327664)) (node (node (lf 918828891648401540) (lf 819749694678155308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622825) (lf 82472901722126) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 9076843027138708570180) (lf 47834326425623) (lf 47834326425623)) (lf 136905775325369)) (node (node (lf 7895918115861830975622) (lf 8043483061248158040088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1459212463857246274) (lf 9002956941965119864846) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1810525) (lf 137455463252086) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 1384489) (lf 115457848393736) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 111061680865316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257863) (lf 3227987))) (node (node (node (lf 10134610055) (lf 702645109250031640) (lf 10134610055) (lf 10134610055)) (node (lf 16308986037) (lf 7305658327697637818380) (lf 16308986037) (lf 16308986037)) (node (lf 14027448521) (lf 9224281854147646013476) (lf 14027448521) (lf 14027448521)) (lf 1675407239156768852)) (node (node (lf 113810124972175) (lf 1144009971319988270) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107741) (lf 127552879132686) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 8560235114981610897478) (lf 135804116164807) (lf 135804116164807)) (lf 139105067229371)) (node (node (lf 972878684850667656) (lf 7379517376979811090472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 47834058006599) (lf 107762206408726) (lf 47834058006599) (lf 47834058006599)) (lf 14832738461) (lf 3326231)) (node (node (lf 97318121808009) (lf 7453367386077380771848) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385855918146) (lf 137450094542886) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 756690503801831452) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443187381) (lf 9224254819355742208012) (lf 16443187381) (lf 16443187381)) (node (lf 133605092925651) (lf 9076707902657212792870) (lf 133605092925651) (lf 133605092925651)) (lf 9150688575524852891828)) (node (node (lf 114908697059465) (lf 1080976068271767619) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341855) (lf 9224110705267177717774) (lf 8523341855) (lf 8523341855)) (node (lf 5973385289) (lf 115462277578826) (lf 5973385289) (lf 5973385289)) (lf 139105067049149)) (node (node (lf 122058542669966) (lf 9298077847537477845046) (lf 122058542669966) (lf 122058542669966)) (node (lf 7896134315035445444742) (lf 7453367393773962166294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17114587343) (lf 3473729)) (node (node (lf 1425580) (lf 8560235080896750436360) (lf 1425580) (lf 1425580)) (node (lf 100344237589254090412032012) (lf 135253218738246) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792478765) (lf 3441009))) (node (node (node (lf 42334217674763) (lf 963857187447791646) (lf 42334217674763) (lf 42334217674763)) (node (lf 16577388711) (lf 115458116829196) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771155) (lf 9224263857341322543172) (lf 134704738771155) (lf 134704738771155)) (lf 140204310323383)) (node (node (lf 5704687645) (lf 1117010363385823299) (lf 5704687645) (lf 5704687645)) (node (lf 1548465) (lf 7748524301755060109326) (lf 1548465) (lf 1548465)) (node (lf 1794139) (lf 8707908153360427843666) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 1026915284316102788) (lf 8559928836122088685576) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455614661) (lf 9224281846451064619030) (lf 114912455614661) (lf 114912455614661)) (lf 1876163) (lf 3539273)) (node (node (lf 130304007577765) (lf 78074720927756) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 134155988795496) (lf 130306960629901) (lf 130306960629901)) (lf 1080994217999302828) (lf 3342711)))) (node (node (node (node (lf 106662426886276) (lf 810727102260609040) (lf 106662426886276) (lf 106662426886276)) (node (lf 16174686383) (lf 129751768203276) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 107763145932836) (lf 999913480378728590) (lf 999913480378728590)) (lf 2007283)) (node (node (lf 25839664226315) (lf 954857684640227372) (lf 25839664226315) (lf 25839664226315)) (node (lf 16845873339) (lf 8559964868217642598414) (lf 16845873339) (lf 16845873339)) (node (lf 65426780905495) (lf 9224434994127162933316) (lf 65426780905495) (lf 65426780905495)) (lf 136904835801273)) (node (node (lf 7896026205551422750854) (lf 7895963151853741735960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377215173) (lf 9076842997451894620174) (lf 125908377215173) (lf 125908377215173)) (lf 8389369941) (lf 3211535)) (node (node (lf 57727112241189) (lf 134149546344456) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 1343524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15503777959) (lf 3359063))) (node (node (node (lf 13355901063) (lf 783709902542848024) (lf 13355901063) (lf 13355901063)) (node (lf 16308953235) (lf 91268860657676) (lf 16308953235) (lf 16308953235)) (node (lf 16174948557) (lf 129753378816036) (lf 16174948557) (lf 16174948557)) (lf 136905641320629)) (node (node (lf 927828394321764486) (lf 927841584031490102) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16980091067) (lf 135249460641806) (lf 16980091067) (lf 16980091067)) (node (lf 122609976533143) (lf 9224317901636362715206) (lf 122609976533143) (lf 122609976533143)) (lf 1144052860663513274)) (node (node (lf 6241361933) (lf 9150566937645734903848) (lf 6241361933) (lf 6241361933)) (node (lf 1468220762757849154) (lf 127553416003606) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 8523604059) (lf 3227941)) (node (node (lf 128104447385737) (lf 107761266884616) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 127556503011396) (lf 120410416455883) (lf 120410416455883)) (lf 136904835670185) (lf 3228003))) (node (node (node (lf 6198790635083801870468) (lf 927827290380328988) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 134702591025317) (lf 8707754992490189996044) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953375891) (lf 9076843010646034153510) (lf 120410953375891) (lf 120410953375891)) (lf 69827109511255)) (node (node (lf 114910844559497) (lf 963883575726948419) (lf 114910844559497) (lf 114910844559497)) (node (lf 17114325179) (lf 8560036925811680657422) (lf 17114325179) (lf 17114325179)) (node (lf 103972048106303450790821912) (lf 8707908148962381332554) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 6124949611188743929864) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9002893895968383074326) (lf 1646665) (lf 1646665)) (lf 1827037) (lf 3195205)) (node (node (lf 59926403915789) (lf 9076743914961557405704) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 129755928952906) (lf 114912724082829) (lf 114912724082829)) (lf 62129722466349) (lf 3539313))) (node (node (node (lf 42334217805837) (lf 1144001175226966046) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651826838) (lf 8707908114877520871436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 111063828348996) (lf 134704738771141) (lf 134704738771141)) (lf 9372063017957968232630)) (node (node (lf 30238650343447) (lf 1117024657037197379) (lf 30238650343447) (lf 30238650343447)) (node (lf 565315) (lf 9002902898769591320590) (lf 565315) (lf 565315)) (node (lf 138003542139091) (lf 129756465823826) (lf 138003542139091) (lf 138003542139091)) (lf 3252619)) (node (node (lf 1324083581899038754) (lf 9076437670186895654920) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107132035271) (lf 9002956946363166375958) (lf 128107132035271) (lf 128107132035271)) (lf 15906709733) (lf 3293515)) (node (node (lf 8707709976289488437388) (lf 7305586270103599759372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 134156257230956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761) (lf 3187075)))) (node (node (node (node (lf 11074117765) (lf 954842291477176336) (lf 11074117765) (lf 11074117765)) (node (lf 11879653521) (lf 137448349712396) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 8560181053094384680996) (lf 5436465225) (lf 5436465225)) (lf 16846315731)) (node (node (lf 43433863553039) (lf 900815587818102830) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845889723) (lf 9076473702282449567758) (lf 16845889723) (lf 16845889723)) (node (lf 119311441748167) (lf 9224480030123436720196) (lf 119311441748167) (lf 119311441748167)) (lf 1121530463204868280)) (node (node (lf 5972893705) (lf 7822320290746845429784) (lf 5972893705) (lf 5972893705)) (node (lf 117111747289221) (lf 9076861011850404134926) (lf 117111747289221) (lf 117111747289221)) (lf 14832853205) (lf 3522833)) (node (node (lf 101716168335525) (lf 7453223270889304653832) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829174317131) (lf 107763280150566) (lf 58829174317131) (lf 58829174317131)) (lf 66528037642281) (lf 3293529))) (node (node (node (lf 22541666230281) (lf 927825091357073432) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053122248850) (lf 7305793435686459179020) (lf 133053122248850) (lf 133053122248850)) (node (lf 16174948497) (lf 107763280150566) (lf 16174948497) (lf 16174948497)) (lf 136905641205941)) (node (node (lf 1187857) (lf 954873077803057219) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 7305649321597894688782) (lf 12684992669) (lf 12684992669)) (node (lf 8191327264458147414166) (lf 129755660517446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 120958896808076) (lf 9150539918246993887276) (lf 120958896808076) (lf 120958896808076)) (node (lf 127008023060679) (lf 135249997512726) (lf 127008023060679) (lf 127008023060679)) (lf 8523603999) (lf 3162407)) (node (node (lf 8560118009301034123428) (lf 108860778528776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860593516738) (lf 135253084520516) (lf 119860593516738) (lf 119860593516738)) (lf 9150634525732254580904) (lf 3178857))) (node (node (node (lf 7379454317793767399558) (lf 1134992876326379548) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416639143) (lf 7748542315054057996300) (lf 12416639143) (lf 12416639143)) (node (lf 8929206032956583854226) (lf 9076897053841562697766) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1684415537923154006)) (node (node (lf 936845489248256136) (lf 1144027563506122819) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819226783) (lf 9224119712466432475150) (lf 12819226783) (lf 12819226783)) (node (lf 14564384921) (lf 9224416983027188301898) (lf 14564384921) (lf 14564384921)) (lf 69827243728959)) (node (node (lf 1315079681447600162) (lf 7748263089678137262088) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 40136939708425) (lf 108861718052886) (lf 40136939708425) (lf 40136939708425)) (lf 1810641) (lf 3342661)) (node (node (lf 15906250925) (lf 9076861008551869251592) (lf 15906250925) (lf 15906250925)) (node (lf 130306960629963) (lf 127557442535506) (lf 130306960629963) (lf 130306960629963)) (lf 13429734148749316948012) (lf 3309941))) (node (node (node (lf 112710479126669) (lf 900812289283219496) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 129751768203276) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 8560235113882099269700) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929)) (node (node (lf 1252047977422454807) (lf 1144050653250650179) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1614019) (lf 8707773007988211138574) (lf 1614019) (lf 1614019)) (node (lf 138003676356811) (lf 137453047332946) (lf 138003676356811) (lf 138003676356811)) (lf 3326211)) (node (node (lf 96218610196615) (lf 8559964864919107715080) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 129752439291926) (lf 128106595147913) (lf 128106595147913)) (lf 16443613413) (lf 3440973)) (node (node (lf 12819226791) (lf 8707538819708075819020) (lf 12819226791) (lf 12819226791)) (node (lf 52232104534087) (lf 2015350) (lf 52232104534087) (lf 52232104534087)) (lf 13577312604388730732592) (lf 3391869))))) (node (node (node (node (node (lf 141841429446666) (lf 3506559) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703085) (lf 90169349013516) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 7231871364596804927524) (lf 114912858267791) (lf 114912858267791)) (lf 132506990739632)) (node (node (lf 112711552966797) (lf 1116985074618007587) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 137448349712396) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 8707908145663846449220) (lf 48934106488855) (lf 48934106488855)) (lf 136905775554793)) (node (node (lf 118208171532435) (lf 9298122862643030704144) (lf 118208171532435) (lf 118208171532435)) (node (lf 11953868503918762827842) (lf 8560235084195285319694) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1126021967399051466) (lf 9076897090125446414440) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3178761)) (node (node (lf 1035923583082487942) (lf 107761266884616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595131529) (lf 91270471270436) (lf 128106595131529) (lf 128106595131529)) (lf 15369543845) (lf 3457359))) (node (node (node (lf 10134560903) (lf 1116971880478695440) (lf 10134560903) (lf 10134560903)) (node (lf 12282405011) (lf 90169349013516) (lf 12282405011) (lf 12282405011)) (node (lf 5436416017) (lf 111061680865316) (lf 5436416017) (lf 5436416017)) (lf 68727597867061)) (node (node (lf 9961593105863934074890) (lf 1080959575597277230) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8389107765) (lf 108861181181966) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 9002920943954426413126) (lf 122609976631495) (lf 122609976631495)) (lf 13946306041455445885018)) (node (node (lf 101165338640520) (lf 7822176178857304195102) (lf 101165338640520) (lf 101165338640520)) (node (lf 8412670170696942895236) (lf 9224470993237368012814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16980353237) (lf 3162391)) (node (node (lf 101716168335497) (lf 91268592222216) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033081278475) (lf 1359910) (lf 50033081278475) (lf 50033081278475)) (lf 1621361843598065704) (lf 3440993))) (node (node (node (lf 1188989886728896521) (lf 1134990677303123992) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7852204085) (lf 107761535320076) (lf 7852204085) (lf 7852204085)) (node (lf 1522266157712302146) (lf 8560199068592405823526) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9298276040563618513108)) (node (node (lf 97316511015053) (lf 1135017065582231619) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228309023) (lf 90169483231246) (lf 4228309023) (lf 4228309023)) (node (lf 1777753) (lf 9224480031222948347974) (lf 1777753) (lf 1777753)) (lf 14020088509751603462204)) (node (node (lf 104464276177038) (lf 7822338320538517733428) (lf 104464276177038) (lf 104464276177038)) (node (lf 127007486173319) (lf 7748380190965030502422) (lf 127007486173319) (lf 127007486173319)) (lf 14967038159) (lf 3326247)) (node (node (lf 12550791341) (lf 9002920909869565952008) (lf 12550791341) (lf 12550791341)) (node (lf 59929625468997) (lf 129755660517446) (lf 59929625468997) (lf 59929625468997)) (lf 8255266891) (lf 3178861))) (node (node (node (lf 1197998183750402059) (lf 927828389891956766) (lf 1197998183750402059) (lf 1197998183750402059)) (node (lf 12819292311) (lf 9076707888363561631756) (lf 12819292311) (lf 12819292311)) (node (lf 7852433491) (lf 108864805060676) (lf 7852433491) (lf 7852433491)) (lf 136905775440055)) (node (node (lf 3557007385) (lf 1135023662652096579) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 107761669537806) (lf 1564857) (lf 1564857)) (node (lf 14564270233) (lf 137452510462026) (lf 14564270233) (lf 14564270233)) (lf 140204511576254)) (node (node (lf 125906229502117) (lf 78074452492296) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 111060741341206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 194620672196642) (lf 3342663)) (node (node (lf 15906349229) (lf 78074720927756) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 137453047332946) (lf 130306960629957) (lf 130306960629957)) (lf 139104127393965) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 756683906732064784) (lf 1204359) (lf 1204359)) (node (lf 11879702701) (lf 111060070252556) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 9076545771971115532324) (lf 122609439662223) (lf 122609439662223)) (lf 16577896691)) (node (node (lf 918828892453732493) (lf 900814488306475052) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 6051207674188580175886) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 129755526299716) (lf 65426781003799) (lf 65426781003799)) (lf 136905641238745)) (node (node (lf 7896026205551489900690) (lf 6198817661073102192664) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 117111747322053) (lf 9224317870850037137422) (lf 117111747322053) (lf 117111747322053)) (lf 6241869901) (lf 3490059)) (node (node (lf 26940786663461) (lf 127552476479496) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 115459727441956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257831) (lf 3277139))) (node (node (node (lf 11208351879) (lf 711652308504789016) (lf 11208351879) (lf 11208351879)) (node (lf 16308936851) (lf 7453232280287582666764) (lf 16308936851) (lf 16308936851)) (node (lf 16174948559) (lf 8560235096289913225252) (lf 16174948559) (lf 16174948559)) (lf 1675407239156768820)) (node (node (lf 113811198713999) (lf 1116991671687995444) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 129751902421006) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 8707809067571555745862) (lf 118211661586583) (lf 118211661586583)) (lf 139105067032763)) (node (node (lf 118759605084296) (lf 7896026211044618059816) (lf 118759605084296) (lf 118759605084296)) (node (lf 12027664488512367419458) (lf 108861718052886) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16980353181) (lf 3522841)) (node (node (lf 128104984289445) (lf 7748515291257270468616) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291179273090748661770) (lf 108864805060676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136904835899593) (lf 3539297))) (node (node (node (lf 110511187370117) (lf 774704902311346204) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685058213) (lf 7453376395475658784780) (lf 12685058213) (lf 12685058213)) (node (lf 118211795902611) (lf 9224281855247157641254) (lf 118211795902611) (lf 118211795902611)) (lf 9298262528114529304756)) (node (node (lf 114910844559503) (lf 1117004865827602499) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819325111) (lf 7305658328797149446158) (lf 12819325111) (lf 12819325111)) (node (lf 8120901705) (lf 9002956974950468698186) (lf 8120901705) (lf 8120901705)) (lf 139104664527069)) (node (node (lf 999903581552427150) (lf 9371864823832450269238) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8486430125394151096454) (lf 7748515298953851863062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 14966972575) (lf 3522881)) (node (node (lf 1523884) (lf 8707809033486695284744) (lf 1523884) (lf 1523884)) (node (lf 100344827939109294114947084) (lf 137452242026566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 59930564993069) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 1080950779504255006) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577388695) (lf 9002956940865608237068) (lf 16577388695) (lf 16577388695)) (node (lf 121510330785989) (lf 7748542345840383574084) (lf 121510330785989) (lf 121510330785989)) (lf 140204310192311)) (node (node (lf 151738242203672) (lf 1144031961552699459) (lf 151738242203672) (lf 151738242203672)) (node (lf 1515697) (lf 8560181040999756775438) (lf 1515697) (lf 1515697)) (node (lf 67626072694859) (lf 127557442535506) (lf 67626072694859) (lf 67626072694859)) (lf 3195139)) (node (node (lf 1026919682362613892) (lf 8707502788712033533960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125765) (lf 8560235088593331830806) (lf 119310502125765) (lf 119310502125765)) (lf 1990887) (lf 3162443)) (node (node (lf 103915460010125) (lf 82472767504396) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 135255500439656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135039063399170220) (lf 3424633)))) (node (node (node (node (lf 9463472261) (lf 900799095143686160) (lf 9463472261) (lf 9463472261)) (node (lf 11879686313) (lf 1146892) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378695822) (lf 9002893903664964468772) (lf 999913480378695822) (lf 999913480378695822)) (lf 16846348531)) (node (node (lf 43431850270731) (lf 1080958476085649452) (lf 43431850270731) (lf 43431850270731)) (node (lf 16845873339) (lf 8707538820807587446798) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215151174) (lf 134153572876356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521933528)) (node (node (lf 1253401) (lf 8043537104443686584344) (lf 1253401) (lf 1253401)) (node (lf 117111478853765) (lf 9224416950041839468558) (lf 117111478853765) (lf 117111478853765)) (lf 8389369933) (lf 3244303)) (node (node (lf 57727112241161) (lf 135249057988616) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 134151425392676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1108013067185733798) (lf 3424599))) (node (node (node (lf 13356032135) (lf 810731500307120152) (lf 13356032135) (lf 13356032135)) (node (lf 16308986003) (lf 9002758782482003574796) (lf 16308986003) (lf 16308986003)) (node (lf 14027432081) (lf 7453367402570055188518) (lf 14027432081) (lf 14027432081)) (lf 139104664576213)) (node (node (lf 927837190414786694) (lf 1080963973643788342) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685058221) (lf 137448483930126) (lf 12685058221) (lf 12685058221)) (node (lf 135804653068439) (lf 8707908146763358076998) (lf 135804653068439) (lf 135804653068439)) (lf 1144052860663316666)) (node (node (lf 12617752716) (lf 7822230229749414133804) (lf 12617752716) (lf 12617752716)) (node (lf 118211393167559) (lf 129752439291926) (lf 118211393167559) (lf 118211393167559)) (lf 6376054863) (lf 3260709)) (node (node (lf 128104984289417) (lf 9002893888271801679880) (lf 128104984289417) (lf 128104984289417)) (node (lf 981897982156300482) (lf 129755526299716) (lf 981897982156300482) (lf 981897982156300482)) (lf 9150666052579048063176) (lf 3260771))) (node (node (node (lf 7379382255801213173892) (lf 954848888546943004) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1098981675520925860) (lf 108861046964236) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206034056162730178) (lf 129753513033766) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 69827109511223)) (node (node (lf 792713258540826760) (lf 1080977167783411779) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819292335) (lf 8707610878401625505806) (lf 12819292335) (lf 12819292335)) (node (lf 14564384981) (lf 127556905664586) (lf 14564384981) (lf 14564384981)) (lf 1139548160517701820)) (node (node (lf 10773132750418941878306) (lf 7231754255613330292744) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 44535120453701) (lf 9076680872263355498518) (lf 44535120453701) (lf 44535120453701)) (lf 1827033) (lf 3227973)) (node (node (lf 11068532865974057410572) (lf 9224317867551502254088) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793849541) (lf 1654858) (lf 121509793849541) (lf 121509793849541)) (lf 68726792233005) (lf 3178869))) (node (node (node (lf 9887797121270329483274) (lf 774711499381112872) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825655861) (lf 127552744914956) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 9002920942854914785348) (lf 134705007206597) (lf 134705007206597)) (lf 9150697582724241866934)) (node (node (lf 47830836387863) (lf 1135039055815114819) (lf 47830836387863) (lf 47830836387863)) (node (lf 581699) (lf 9224263827654508593166) (lf 581699) (lf 581699)) (node (lf 138003542139083) (lf 9003074072938827055186) (lf 138003542139083) (lf 138003542139083)) (lf 3260675)) (node (node (lf 1324087979945549858) (lf 82472499068936) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114912455614601) (lf 9076743922658138800150) (lf 114912455614601) (lf 114912455614601)) (lf 16443580645) (lf 3342667)) (node (node (lf 1433647) (lf 7453160222693544607756) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 135255768875116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695729) (lf 3219847)))) (node (node (node (node (lf 13221601413) (lf 954842291477438480) (lf 13221601413) (lf 13221601413)) (node (lf 16174686377) (lf 7231862344203410636812) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 108862657576996) (lf 7583965263) (lf 7583965263)) (lf 2056435)) (node (node (lf 25840603750411) (lf 918829986596020270) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056379) (lf 9224047654872394416142) (lf 2056379) (lf 2056379)) (node (lf 135804250415315) (lf 7748542346939895201862) (lf 135804250415315) (lf 135804250415315)) (lf 2056315)) (node (node (lf 10330573028832560988168) (lf 7896107267041817853976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 125907840311429) (lf 9224434964440348983310) (lf 125907840311429) (lf 125907840311429)) (lf 14832853197) (lf 3178773)) (node (node (lf 92919941079177) (lf 8707601867903835865096) (lf 92919941079177) (lf 92919941079177)) (node (lf 43435877294091) (lf 108862791794726) (lf 43435877294091) (lf 43435877294091)) (lf 62129453998121) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 954846689523949592) (lf 40133852274697) (lf 40133852274697)) (node (lf 133053390684306) (lf 7453367388276404027404) (lf 133053390684306) (lf 133053390684306)) (node (lf 8855378520966094717072) (lf 9076680881059448520742) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905641074869)) (node (node (lf 9346855575561) (lf 963880277192015939) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 7453223274187839537166) (lf 16980091053) (lf 16980091053)) (node (lf 9076798002144061571222) (lf 9076861042636729712710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732084845)) (node (node (lf 1302559) (lf 9298113870836938735660) (lf 1302559) (lf 1302559)) (node (lf 118210990497927) (lf 137449020801046) (lf 118210990497927) (lf 118210990497927)) (lf 14967070935) (lf 3211559)) (node (node (lf 8560081976655523119240) (lf 7748542312855034740744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 137452107808836) (lf 1679437) (lf 1679437)) (lf 9150666052579047833768) (lf 3211625))) (node (node (node (lf 7379454317793767399556) (lf 756691603313459230) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12416639127) (lf 8560199054298754662412) (lf 12416639127) (lf 12416639127)) (node (lf 8929206034056095482002) (lf 7453376426261984362564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1684415537923153974)) (node (node (lf 936845489248239752) (lf 963886874261880867) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 17114325167) (lf 7305793436785970806798) (lf 17114325167) (lf 17114325167)) (node (lf 14564368585) (lf 129755928952906) (lf 14564368585) (lf 14564368585)) (lf 1720444884831944766)) (node (node (lf 99517413531813) (lf 8707493781512778776584) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 9224263832052555104278) (lf 57729796874311) (lf 57729796874311)) (lf 1777873) (lf 3162439)) (node (node (lf 12684992677) (lf 134149546344456) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 129756465823826) (lf 121509793849485) (lf 121509793849485)) (lf 13429788191944845393964) (lf 3342709))) (node (node (node (lf 112711552868493) (lf 918826688061136936) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 9003074034455920082956) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 8707809066472044118084) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528440393833)) (node (node (lf 1252047979033067543) (lf 1144052852273938499) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1630403) (lf 111060204470286) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 9076897078030818508882) (lf 138003407855819) (lf 138003407855819)) (lf 3350935)) (node (node (lf 127005875314855) (lf 8707538817509052563464) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 9076861016248450646038) (lf 128107132035269) (lf 128107132035269)) (lf 15906676933) (lf 3457357)) (node (node (lf 11745419407) (lf 82472767504396) (lf 11745419407) (lf 11745419407)) (node (lf 43435743043599) (lf 2048122) (lf 43435743043599) (lf 43435743043599)) (lf 132507057856721) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 684626312694005776) (lf 1106053) (lf 1106053)) (node (lf 3288670225) (lf 91268860657676) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 7453232293481722200100) (lf 122609439695047) (lf 122609439695047)) (lf 132506990543024)) (node (node (lf 774704907479523460) (lf 1116985074618228776) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622837) (lf 9076897039547911536652) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254295) (lf 127556503011396) (lf 65426915254295) (lf 65426915254295)) (lf 136905775456473)) (node (node (lf 118209782210711) (lf 6198808653873847435288) (lf 118209782210711) (lf 118209782210711)) (node (lf 1459208065542299714) (lf 8707809036785230168078) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1126020867820241098) (lf 137454792163436) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211529)) (node (node (lf 1035927981128999046) (lf 108860778528776) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035209) (lf 107763145932836) (lf 128107132035209) (lf 128107132035209)) (lf 9003074085041038983332) (lf 3162451))) (node (node (node (lf 11208302727) (lf 1134986279256612880) (lf 11208302727) (lf 11208302727)) (node (lf 16308953269) (lf 9002749775282748817420) (lf 16308953269) (lf 16308953269)) (node (lf 7583965201) (lf 9002920925262728740900) (lf 7583965201) (lf 7583965201)) (lf 66528305913909)) (node (node (lf 113809185431687) (lf 1116988373153112110) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094009373) (lf 111060204470286) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 9076707920249398837318) (lf 135804653068499) (lf 135804653068499)) (lf 13946297033705294348346)) (node (node (lf 118757524684936) (lf 7895963155152276619294) (lf 118757524684936) (lf 118757524684936)) (node (lf 8412670172895966150788) (lf 90170020102166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 14832803997) (lf 3211543)) (node (node (lf 128105521160359) (lf 9076545756577952743432) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829174300683) (lf 134151559610406) (lf 58829174300683) (lf 58829174300683)) (lf 132506789404841) (lf 3473761))) (node (node (node (lf 1188989886728962057) (lf 1143997876692082712) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7852171301) (lf 9002893890470824935436) (lf 7852171301) (lf 7852171301)) (node (lf 1522266157846519874) (lf 8707773021182350671910) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9298276040563618513076)) (node (node (lf 114908697059469) (lf 1144024264971190339) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341879) (lf 9002749776382260445198) (lf 8523341879) (lf 8523341879)) (node (lf 5973401685) (lf 8560235117180634153034) (lf 5973401685) (lf 5973401685)) (lf 139105067245805)) (node (node (lf 122056462221454) (lf 8855392017465150701620) (lf 122056462221454) (lf 122056462221454)) (node (lf 127008023044231) (lf 91269531746326) (lf 127008023044231) (lf 127008023044231)) (lf 17114587351) (lf 3522861)) (node (node (lf 12483674284) (lf 9076707886164538376200) (lf 12483674284) (lf 12483674284)) (node (lf 59928551661581) (lf 1622086) (lf 59928551661581) (lf 59928551661581)) (lf 1941613) (lf 3244397))) (node (node (node (lf 1155085) (lf 954849988058570782) (lf 1155085) (lf 1155085)) (node (lf 16577454263) (lf 8560235083095773691916) (lf 16577454263) (lf 16577454263)) (node (lf 7852433477) (lf 9002902928456405270596) (lf 7852433477) (lf 7852433477)) (lf 136905775308983)) (node (node (lf 5704491033) (lf 1144030862041055299) (lf 5704491033) (lf 5704491033)) (node (lf 1564849) (lf 9002893891570336563214) (lf 1564849) (lf 1564849)) (node (lf 16711884953) (lf 9076897073632771997770) (lf 16711884953) (lf 16711884953)) (lf 140204243140798)) (node (node (lf 810742502202318980) (lf 6051171642093026263048) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135164195684672269221896) (lf 9002920917566147346454) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1892581) (lf 3424585)) (node (node (lf 15906218125) (lf 7231763265011608305676) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 129757942218856) (lf 121509793800333) (lf 121509793800333)) (lf 1135039063399366860) (lf 3277175)))) (node (node (node (node (lf 1597575) (lf 774698305241579536) (lf 1597575) (lf 1597575)) (node (lf 11879702697) (lf 115458116829196) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378728646) (lf 7453367401470543560740) (lf 999913480378728646) (lf 999913480378728646)) (lf 16846332147)) (node (node (lf 918828892453707908) (lf 918828887084392492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1531963) (lf 7231799294908138962958) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 9003074065242245660740) (lf 52232641372183) (lf 52232641372183)) (lf 136905641238713)) (node (node (lf 7896026202252887867526) (lf 8043492068447412797464) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125907840344261) (lf 127552879132686) (lf 125907840344261) (lf 125907840344261)) (lf 8389369947) (lf 3244301)) (node (node (lf 31338833174565) (lf 129751499767816) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 127554355527716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577781959) (lf 3293523))) (node (node (node (lf 13355835527) (lf 756688304778575896) (lf 13355835527) (lf 13355835527)) (node (lf 12550856851) (lf 7748380185467472363532) (lf 12550856851) (lf 12550856851)) (node (lf 14027448465) (lf 115459727441956) (lf 14027448465) (lf 14027448465)) (lf 1675405039931916340)) (node (node (lf 113811198828687) (lf 1135006070465912884) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 1163278) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164759) (lf 115462009143366) (lf 135804116164759) (lf 135804116164759)) (lf 140204578660539)) (node (node (lf 1286173) (lf 8043744278822639026216) (lf 1286173) (lf 1286173)) (node (lf 1468216364308684866) (lf 111060741341206) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1826911) (lf 3178789)) (node (node (lf 101716168319113) (lf 8560172030501967134728) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291233316286277107722) (lf 111063828348996) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 136904835899561) (lf 3162467))) (node (node (node (lf 110512261177481) (lf 783712101566103580) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443220149) (lf 7748524300655548481548) (lf 16443220149) (lf 16443220149)) (node (lf 133605361361107) (lf 115459861659686) (lf 133605361361107) (lf 133605361361107)) (lf 9298276040562678857908)) (node (node (lf 97316510998665) (lf 1135019264605519939) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325103) (lf 7453232281387094294542) (lf 12819325103) (lf 12819325103)) (node (lf 5973286937) (lf 9076743951245441122378) (lf 5973286937) (lf 5973286937)) (lf 1139548161054703836)) (node (node (lf 303139) (lf 5534653800828964536328) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 8707745990788493377558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114587295) (lf 3547567)) (node (node (lf 1523886) (lf 115457848393736) (lf 1523886) (lf 1523886)) (node (lf 114912724082885) (lf 115462277578826) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 42333143965709) (lf 1116979577060089886) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642742935) (lf 9076743917160580661260) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206611) (lf 8560199085085080240196) (lf 134705007206611) (lf 134705007206611)) (lf 9372063017957968363734)) (node (node (lf 151738242203676) (lf 1117012562409111619) (lf 151738242203676) (lf 151738242203676)) (node (lf 104466222612656) (lf 8707754993589701623822) (lf 104466222612656) (lf 104466222612656)) (node (lf 12765570287955625001034) (lf 9003056058540317540434) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3219847)) (node (node (lf 1026919682631049348) (lf 78074452492296) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147973) (lf 8707809041183276679190) (lf 128106595147973) (lf 128106595147973)) (lf 1892547) (lf 3195211)) (node (node (lf 130304812884133) (lf 6124994649384040972300) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 137454523727976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413527748780) (lf 3449251)))) (node (node (node (node (lf 11074084997) (lf 918813493921603600) (lf 11074084997) (lf 11074084997)) (node (lf 11879686289) (lf 134149814779916) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 7453376408669798318116) (lf 1712209) (lf 1712209)) (lf 16577880275)) (node (node (lf 25840603766799) (lf 1116987273641484332) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564859) (lf 82472901722126) (lf 1564859) (lf 1564859)) (node (lf 103366625961301253300994070) (lf 135253084520516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1121531563521802424)) (node (node (lf 1677910025) (lf 6641602569237720039448) (lf 1677910025) (lf 1677910025)) (node (lf 125907571875973) (lf 129751902421006) (lf 125907571875973) (lf 125907571875973)) (lf 6241755165) (lf 3440913)) (node (node (lf 57727112224777) (lf 137448081276936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 135250937036836) (lf 1663051) (lf 1663051)) (lf 1908841) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 900803493190197272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266796671122) (lf 9076545758776975998988) (lf 102266796671122) (lf 102266796671122)) (node (lf 16174948553) (lf 7748515307749944885286) (lf 16174948553) (lf 16174948553)) (lf 139104933028021)) (node (node (lf 927837191354318991) (lf 918844280247222339) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058205) (lf 6125057700878335901710) (lf 12685058205) (lf 12685058205)) (node (lf 135804116066455) (lf 9003056051943247773766) (lf 135804116066455) (lf 135804116066455)) (lf 1135045111048782010)) (node (node (lf 14765236364) (lf 9150395803058917769260) (lf 14765236364) (lf 14765236364)) (node (lf 127007486189767) (lf 1228822) (lf 127007486189767) (lf 127007486189767)) (lf 6376054815) (lf 3309861)) (node (node (lf 128105521160329) (lf 9076680864566774104072) (lf 128105521160329) (lf 128105521160329)) (node (lf 113263389532354) (lf 1605700) (lf 113263389532354) (lf 113263389532354)) (lf 9150666052579048063144) (lf 3309923))) (node (node (node (lf 7379454313395251101828) (lf 1080949679992627228) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1499191) (lf 9002902897670079692812) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 134151559610406) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 66528440148023)) (node (node (lf 936828446616682632) (lf 1117005965339246659) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12819292319) (lf 91268994875406) (lf 12819292319) (lf 12819292319)) (node (lf 14564384969) (lf 9003056054142271029322) (lf 14564384969) (lf 14564384969)) (lf 1139544861982818492)) (node (node (lf 1315075283132653602) (lf 7305541231908302716936) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 48933166964805) (lf 9224254824853300346902) (lf 48933166964805) (lf 48933166964805)) (lf 1827025) (lf 3260741)) (node (node (lf 11879686309) (lf 127552476479496) (lf 11879686309) (lf 11879686309)) (node (lf 130305886871749) (lf 134153975529546) (lf 130305886871749) (lf 130305886871749)) (lf 13429788193594314408012) (lf 3228021))) (node (node (node (lf 95117487743109) (lf 783718698635870248) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639529) (lf 9003056020057410568204) (lf 8120639529) (lf 8120639529)) (node (lf 990910679573217476) (lf 9076707919149887209540) (lf 990910679573217476) (lf 990910679573217476)) (lf 9372063017957162926262)) (node (node (lf 47832447000599) (lf 1144046255204073539) (lf 47832447000599) (lf 47832447000599)) (node (lf 614467) (lf 7748542316153569624078) (lf 614467) (lf 614467)) (node (lf 122610245066955) (lf 134154512400466) (lf 122610245066955) (lf 122610245066955)) (lf 3293443)) (node (node (lf 1324087980348203042) (lf 7231799291609604079624) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128107668906183) (lf 127553416003606) (lf 128107668906183) (lf 128107668906183)) (lf 15638241477) (lf 3375437)) (node (node (lf 11879702695) (lf 7748308127873434304524) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 137454792163436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792527724592) (lf 3244411)))) (node (node (node (node (lf 13221798021) (lf 963849490866397200) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 7305649320498383061004) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 7748542328248197529636) (lf 5436448841) (lf 5436448841)) (lf 1990867)) (node (node (lf 43432789794827) (lf 927837185984978990) (lf 43432789794827) (lf 43432789794827)) (node (lf 1548349) (lf 90169483231246) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 8560199086184591867974) (lf 119311441748119) (lf 119311441748119)) (lf 69827377979499)) (node (node (lf 101715094462601) (lf 6641602571436743295004) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172896167502018) (lf 134149948997646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16980353243) (lf 3277077)) (node (node (lf 128104447402149) (lf 7231871349203642138632) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829979623499) (lf 111061815083046) (lf 58829979623499) (lf 58829979623499)) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 981868287690825752) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053390700690) (lf 7748515293456293724172) (lf 133053390700690) (lf 133053390700690)) (node (lf 1728595) (lf 7453376409769309945894) (lf 1728595) (lf 1728595)) (lf 139104664461525)) (node (node (lf 10035389090457605750796) (lf 981894675969933379) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16980091037) (lf 7748371179367729233934) (lf 16980091037) (lf 16980091037)) (node (lf 9076770979996205891734) (lf 134153707094086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 68727732019261)) (node (node (lf 34636696838159) (lf 9298122878036193493036) (lf 34636696838159) (lf 34636696838159)) (node (lf 127007083520135) (lf 7453223278585886048278) (lf 127007083520135) (lf 127007083520135)) (lf 14967070927) (lf 3227943)) (node (node (lf 8560118005452542083208) (lf 8560199052099731406856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710789) (lf 111063962566726) (lf 59928551710789) (lf 59928551710789)) (lf 9150666052578913616040) (lf 3260777))) (node (node (node (lf 1006739467) (lf 783713201077731358) (lf 1006739467) (lf 1006739467)) (node (lf 16577405111) (lf 8707773006888699510796) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 7748524331441874059332) (lf 1744981) (lf 1744981)) (lf 1684412239320891446)) (node (node (lf 1237139) (lf 1080980466318344227) (lf 1237139) (lf 1237139)) (node (lf 17114325151) (lf 7748515294555805351950) (lf 17114325151) (lf 17114325151)) (node (lf 16711885013) (lf 9076861044835752968266) (lf 16711885013) (lf 16711885013)) (lf 1720444884563509310)) (node (node (lf 95119098552453) (lf 9002641686692668473352) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 7748542320551616135190) (lf 57729259986953) (lf 57729259986953)) (lf 122060556402896) (lf 3211591)) (node (node (lf 11611185293) (lf 135249057988616) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871693) (lf 1720402) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091597) (lf 3162487))) (node (node (node (lf 95118293049477) (lf 927833887450095656) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639129) (lf 9076861010750892507148) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716100) (lf 115461874925636) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 66528306077785)) (node (node (lf 1252047979033116695) (lf 7822104113566684741648) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1663171) (lf 9002920913168100835342) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675210) (lf 129757942218856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3449251)) (node (node (lf 127005875364007) (lf 9002686722688942260232) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 134150485868566) (lf 114912455598217) (lf 114912455598217)) (lf 15906676901) (lf 3490125)) (node (node (lf 12819226767) (lf 9002686724887965515788) (lf 12819226767) (lf 12819226767)) (node (lf 12322848423588720623686) (lf 135256305746036) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 132507057856689) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p31941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f243ec471f8f921c7a3d3c7e50f8d1c3e3f2870e8f4b1fd43de47078fea1c1a3d1c7f30fa91e6e3f987ba8acb1edc2b245518f4e1542386c7a50aa11bee3d1855089a71e6c26940658e1a0192002c6fb0009110e17c8442888f0be422345fb85f634e20bac15102e905ce0a8817286670bd419942098846082203fc07f0bf5363e29f8d8e9b8b007c6e24de985f637aa6ddc2fb1bd1366e0a78d9a9b3f00cc6cf4d9185f636423d0c4dd0f41200614188009b0b0bec6c2432385f60c8a1dbc2ff076d0c8617d8320864f0bec19344598602116222bc30108ad11561808454863f0bec18f434f85fa0d3a1a5c2fd06950d3617e834c88b70c0422d445d860211721dac2ff07690ee617f83b89b330bec6dd47a98a4236623a6c6bb0d6d0b8617085510f521d32712c2e10e9e1d32711c02f06a13886061808a9a77054469d4d5985ea12246ac4d5380c6354a70fc1f5039d387668c87309c3707f401680b89ab313b46ac4e1980320e4a70bc1e70399020e04180129c2b07f401681889c270bfc2b84e1183fa00b42b882310311383e10081ca9c1b095c11d4e0b8c3e15c26d1c14f1b45382624983329abf009c6af4e078cfa197a3f3c7c90fcd056e0a7815a8ff31f243fc4e05803235223afc7f50ebe0cbe17a832e9c0701dc0f94da382b61cbe2b28da30e5d36e60a78db89c03007c0b54d6985ea35a46884dff9a261d4a6fec3f91ae905de17a815102ed347e17a8d1e8f6b1ed42234d3f9a7e05d23dcc7b90ac935be00b80129a4f008c6af4d1b8ade159c00e83228f671ecc693463f82a235ba02ec5651a360cba02dc05d000e016a31ac6350c7e15c22fdc2bb02750826104859d0bf537ee10b80d89bf3150437343918876087c06d438f871e15741c84df7857e1b526c7c4291b1d37d6218851d0abd37ce21c80d89be3190429286d29bdf044c0868025050a04b26f6c6151ba936ee00c85771b7537ae2be83229bd315f41934de78aa6155c1f94de589ae15146f1c42b0abd372e17682e51b95378601580b09b87136c0944dad804a36b23a2c74502e90c9619083250afa0fca3e8c1fd039d1dae1b78dc28e371c6c3a7876a8e331f443d587189bbf082c21380be9bbb113400947cd8a1a1f326edc015002537660e8808e9baf18342ba8dd58b1215c26e9c2fd00320dc41914dd18b160e526e7c37100b137362c085709b97164c10043bb85fa10241dd4dc98e9617ea6e3c37100ad37162c283249b8715dc2da4dc1805a004a3f0c7f50fc136fe2c186469b7b160c0b64dbb870a0c8a6dcc30b0eb205626dbc0e3002536d630985708f5f346c2b247698ea20c2a2dfc7af0ac916f62df85670b79193e3e787688c93193c2b486489b67006c00947cb8ece1fbc3e54db1802e34826d7c1b302d536b606f80129b5715d4322856d0b6936a601980129b4f34ac3ae47fb8ffa1fea3acc7370e5b1e7c3ac47038e061cb26d2c3070ea315943a88da38fe61eba6d0c57f0bd11e3617b806307591bd6002878d0f921bd26b3c73b0e0b1fcc38241779a7e05da3a2c7451ace0cc26cfc4ad06a1367601983509b37091c0ad4d978a96157a400c21502ba06e21a8c2fd06a11e862188d968dbf154436f88010f41366615b81389b2f0c341c64d9585f610ac29f8d910fda157c1d984dd064d364e21b860a9b23146c28e83269b1f0ecc20847ed88561fb42af4d8d88ae116430d85049b170bec1924d8982ba070a3f6c36d082119de17e8339002519ce339856d0ced1eb630c823c8f531c0c3d646ff8dfe1fb2380c7010f5215423bfc7ab0efd200640188009b0f0ecc28047278fea1c9a6c2c57706490a6614c861d04c608e26c1c5b30d35360630a85709aff16342b84d7d8ae615c26bdc2b5042a0bba6bcc4dd08620c341ca4d778a521b5a6aac30f0ae1051616881448e7b355439e473f8ee21e2a38ac73f0fca1c526bac2ff077535ce14e81ce8f9b0e641e5434985fa0d222fcc5f90e970b843e687cf0e951fde3f287f69ae30bec1b783488f2718642b844958aa212543d088030f251f163f987c49adf34fc0b947b18f6215926b6c7410e531f2439447638f3e1d8a6b5cd350e751bf637e87449ad31d141998d678dfa1d92377c6ef05ea1d7c1994d6585f23562389c7f50e25358e25680330225354e17a83fd1aa5358637a80049abf00640094d5b85f2356a6aec02301c2004a6adc4891ab30ccc2238d578ebe35563fa87889aa7170c68b47718fca1dc26a8c30b0dd71d4437586e98dd2001239cc6fd0e71353e30e85709a9b0bfc00e83d9064d111617c84449a9734ac3c34d23800a348c0ad471d8fe61c726a4c02500251e3e3cf878e8f6b1ed42b24d478aca11143dac7b51a8b1f243c64d438402073a6a0c36f0b6934fe2b2873d0fea1ec269ec3d70bcd34ee0c981749a7300740094d378f6a159269ac7f30e5d34ce17b85c30de534c606180230169345e68b83b08ee71e7c3b94d2f805e004a379c3af0ee21bcc378c6f10009345e68b87709a5b34643b7476d8eda34ae3f987509a53038c11f4d2785ee159237cc5650f6e1bde37c86f70009349606f802b0025348e39787f30dd1348601180129a3f0ccc68ec75f0dde1bb637680049a371ec468cc7f50ebd345e3798d158f661592689c7f50e7934460a881769a1f1644338444185f21102686c1790375) (ReplayFast.packedGroup 6 0x1f6a7cbce2f08893e561208f649f270c243ac81589f2306740c34f8f831605b27c6c2f30df13e2e0e881ca9f130fcc00e83ec9f0f11843ea4f7f9efe0c2a7c2c0c300a93e0e1d086f8928b25142e789469f03053c37c4f7f829e1d4269fc1511a7d252e350894a9efb06540b94e2181c6187c7104f7b85ee351a719ce330881389e1df8e27075d1d160a8849304b21d127bcc4ad08b93886282845a8e271c4c052471b802a38821b4c71b06d11cbe39781589eef15ac0094f758dfe1c327b9c35306113c7e01a8186910b221478f4f718e5a0c227b7c50307713db62ce81569d433a841844f6b877a07341dc828f09d61a9a7b4c1f503953d9e01881848f6b12343da4f659a6a056a7b1c02700253d861ec83b68f67170c3d9475f87fa1d7c3c64f5f806a0d3a36ec1df003605aa165c2cb0db93d760138017033a01627abc0171ead3d6e30d85709d0b3a142ee474f80521d3a7acc19302e53d5e0ce816a9eab091c0ac4f539a8a11127a8c19302ae35ae6b581729e9f1bf43e146f385ee1bca7a6c57b0ae13d2e12b8f49848208ea76ac18b1da93d1e0148dda9e7b3cf42f64f45829e3cca7a1cd2b06113d0672083329ca339446ba465b8cfa196a79fc04b01653cf60e881568d531fe43544f3b8f1e1cb42308f3b1d6b3ad41844f3b88c2110279cc029069d3cde0f381ca9e6b038c22e41038206370a799c75106113cc62bf85709e5f07442f64f2d8052004a795c7fb0df53ca675a85a49e4f13b4223407580be01d2378c05f0de13c961fc83aa9e47055c790c7311a2605d278fc7b10edf1e942d2475f8ebe1dba78ec32f1e371c2c3b24f19833a3c5278bc3df076d3c5601381849e27122c38743ad86b20eb2788cda7065d0eb619783ad0eb936961ac8da49e1f0a0434c4f0d8a361412785c01f06453c2610986069e0f00d40c44f0585b6052a781c051051204b2780c4dd09aa0d2277fc58108e60db400e8d8a9dfb19f42d04efb817202cc77cc21101b938b62c58e2c9def045402c4ef58e8605ca779c4db02593bc624684429d370efc74d4eef88be13ac22d4eb98af206cc1bd8eb902d60d3410c8e789ddb09640ba4eeb89023ba622f84589dcf052405c4ee5856a08341774ee38d7618b2770c3bf0e1d3b7e33e85a49dbb1184318462d8cfa18b276dc01f0b0a364c10e83230866182a76cc4e102513b5e10c86069dab09040b64ed38fce1d02768caa306b62592767c35b131939a62468e689d9b12241984ecb8a460fca764c42d06993b1e06f8b509d8b0a0c0e04ec384a208ea6c9c01f0b0a364c10e821902d53b0617b86eb1c713afe27584449d7b10d46fd4ebb88ce1fd275cc57903660dec2dc4eb788863ad61a98481069d3ace2b3834c9d63162c1a64e5f870a397a757c4ad1b3e0d3c215834f0f160ddc27c4ead8c36116c22c849b09f13aae35b86b305b237e2754c6b90d620acc36b4ea7802a0162752c2810d2d3a8e071823c9d431d640ab47d987fa1f641974e9f86b20c1a74ec1f51a213a6e1d784eb08b6117c1854e9988e2362a74bc19502e93a562bb836f06453a4e2c08471064d1fce1a987f29d230a2c34b4e8f9c52116a746c4d7098113e627984f90abd3a2e00e83229d131adc36b82e30dcd3a1e12c8d3a9d0b1f142df4e838b020c8a740c4711cff1164714c009064d1e2e30d845c875b34ac183430588861e2c3c387711a560eb4714830484c316341304e7d8dd60c1a130c1a704c2061a3d9c3ad0ee21eca73dc4330c0d39e621686069cef0d4c18f4e758ec60cc2739c55d097939c60d181849cdf11942214e6d8c1e15d42b84e6b806a3962734c25901fd399e00c83711b1539961b5834c9cc7162c1b7834c9cc306440ab4e5f8032361272ec429064539662c58e589cb709646884d2d9a5a0ec23c2c7850aa139661b7834e8f5f1ebc1984e578aee00746c28e5586461354291855e9ca7136434b4e5189d6111a727c2fb0aee15c23b6c76d075939361a9845f1b15392e1ac83309b1b363436e4e4986be0cc2723c363130d391633e862e9c871fbc2b24e419aae110a71fc11701fa1ca46b047e58b0a1f9271ec52d057e04ea71dc3e7064d01d605e80749a3f0ff468f47f38fe60d3260ac463182938e61df8463061538de0cb81569c6b062c0ab4e3389020fe41a84e3188ca366c2218e2f8f1e1cda716c34d06a60c1a715c2bd0dad38a61a983f906991c3e23187d48de302f4378870f00e9389e3b683069bd70bec0094dcd85f6183c6e64dcf8fc2197a6e3c4610885363638088049af71aec2f885d69a73161419348038b0a007c19347fd85f200123fac3bf06151fce1fc83ac8fdf1e3c22147e5803e05ba3ecc3ad06a60ef419147d588861f3e6a5830a8f930dc401480548f8f0eb43b683048f7b09040ad47bb87fa0cca192c2fb06491eae1808d8c8f3f00646e7474f8032371a3a4c2831af50c2e179830a860b0bcc182430985e60c22183c2f3060d055e0a78156865b0bd4196433185ea0cc20acc14f02b105560a78154875b0bdc1d643af85ee0eba1d5c2f707550ec617b83b08e8f1d3c3a340658f560192002c74900091cae3a4872a8e471d2439147118e921c42385c7490e15134e3cf84d28e431e7c39047098f3e1c223c2c7cf0f091df63e7877c8f2b1fbc3ca47678fde1d9a3bcc7fd0ef11e76401879c8f6f)) (q (ReplayFast.packedGroup 6 0x15542ab83511ba20d2a88ac57f20f136f6166816f204a36f2889c36d1b153f9e214861b1f5a186c3c58fe708b54446183839b065d443e2348d84a21b118c2224dc585f63712885c71f0e69442600a8d209eff0bcc7bf51079f8a14fc1dc51058b12393a881c60f0d8e412e35b86b305ba37e235acd73053a0734106861d1aea1ad435c82ef2096440612f824b04711ad6171829b21161ad26a3c2f91a8d43fe2c5836f0aee16e27a9cf530ec11bbe3778788a1fb074c0ab50fb81be042a87cc3331aae110287bc4811ac943d61288dbca1e715d46da50f1831616ea877c02f081202ca742c6bd08ce091c31847178d7a3a1237fc6ff0e2d43b6309823aa1d734ac69a830921d303a40ac4f439e861d72873c3df0bda1ab41dc50e58c3a0a4c35950e384fe061a849c42f21254386141827b030d43261b1867d061243242d2463386f600a41a645b78b6e16e427182870c66186434b50df80a6016421c8dfa89870d6419744bf8986155425f50dd89ae12e20bcc27d041e05e40e0468184f21a0286dc0250225436617982f718b94086071861f204208fc0a282d1029612a486c50218c3e038c16b9021029643662a1845ca1af0f6468d50d58312061c11d823f059e083c14190d3849e0bba868c4dd09aa0d3a867c569045a05ba866c5530ab6104a0f7c1ef03d60bba0f6c0d721263c620f4c1e903da0bba865c4431a97352c184466d85b2151c33686e69be30ae46f850c98e5a1f02863c409076d43168318ec90c11430e1098ffd20c63fda860c5911b0142fe26c8694a17b1c14022426f806209bc0c450bb8916110a85cc467061203b485bc7230eb542d621c80daa1670ee421790b18a7e1052857c52d027142b62168602a0a716140b64f5d804e005c7ae828504fe414c0b650ab83be07327aec0531be63d72854c6d10dae154c28f86e70d71429e1ca834ea14b0b7c2a7814aa147147c36a50a18daa19327d9c1f7038a3eca84fc1cd039e07740eb905d83f60bba7d9c19f0af2072c0e6905d1f6607ec13d8f2aa12f077c84b509d885a3ff40e581d703c2182a84dc1e10afe17aa75cc58b0af2005c0d9802902d6078475c5099a1161b9284bc1cb039a3ebc83450958b123ea23cec5290f39424e10880ad01b14246230900ca11f077c0f083f6a11b154c1fb508b85ba0b4c0e7508989c6137c6e2501185aa4042843c2dd20951ad635a86b90c1e1b5a82bc01f0b0a41ca3cecfc320ae1b52277c79d09dd34e669c83b6a10b084c30550838a7a157c26b84d51b8942066f285451b8a13542af4d39803e161469c83b91e16137429f851b1bc541fe1db8d75069a0d44819c53d206541f60f0857f0bdd41ee2a48f04a0e33ebc10050698036077c36e906920e205ba795c2ad05dd1b0679586c0a0f3001c839c1cd039605ac0b7906d055a41ca83bc5e91ffa072a838c2ad20e11db6000856307821db41855075839a072c839c2cf20e3083c177506f8a5604ea836c16f050605aa7cccf991c8906be00b81af02d941ae1b18306a0d3077c00d86dd050605ba833c54902953fde01a8ff6a0cb02f40225063886e1822830c017033a05ac15a816ca0bf12dc087505d833e16340b58007030d416e01a8350a0b307740e650578566073282ac2ad0399414e2b3818687eb10a420943f187ea156c1f850518562021a827c70b0eb541361ad8306a097152c3735049804e06940c04f078b263c1a823c117008d411633e8ff90b491cfe276873e9e07139478150438a7e151422e504186b20c2281fc4fd0f1540f60e782af039540ee2a586e4a0730aec0e6503783523c5281ac7e70f7d40ce26b8df48e7f0ec439f8446a0630a540e6502f83ce385c046902d856204e2815c3d506da157a811c593006a408a814c1cb204f0b34812c27d2031408e0c2827d039e0b3480dd01b039d408616b8107203f15240a6501d83f6073a80dc1cb2033085415782eea02f119c18450158e461e42809c18120230b340e7500f83ae072a805c02d20154036803830aa01707f40584fb78b1e3eda804c3bd0615401e6a58444a00b122c6b250038c3e11623a2c2f50e8940062f485eb05723ffe29486d29ffb10b410986089ff70d642d1832f1ff31d8c3e04ff78b260d327fac5570ab634a42804ff38ace17bc7f8c5e91fdf10cc3044fed886e180a7f5c549028d3fa607f83330e561d927f3c4d51fcb15142af4fe38012001c68c87071a260cc402381750902045412b810e9fc3187411e4fdf85a2150c0a44e03842e380a68bc2f71a2d3f766898d190662195c0ba4fdb84a208e27ecc0c3002a1c6c0448fd7857604e27eac0dd1fa708440e54fd18cce3a927e7c4d90d313f3626a844909793f2e15a82af1d4612f27e4c0e1095e185c22c4d838516360a7e3c1cf03960abc10b81f29f8b0f5c1db4fc3857a179436a4fc189ce0a340964fbf843e03727a7c1950b4a3d3c0ba4fbd89ce136c3394fbb8c26093c11c4fb989ce04a27dbc033096e0d427dac4e70d353ece2bc816882230e042dd410d821a00340884fb189fa0ee2745c3e91d153ebe0e582cf03993eb628e852308b53eae0478089042e036a7d4c6090c06084c7d3c1db03953e960e581850312076c7d1c27d05dd37f62758dfc9f431ce40ac4f9f877a3dae1fc83b68bb317642eb81d11ed53e7602f86f69f3718c42228f998f1e) (ReplayFast.packedGroup 6 0xee46bb829d0d6d484e2b98b1709d611143c38d2b23ae0c2a908c3df1e2e456c29f84150ab610bc817520f85e615943968d4709d64022906c51b0a460ee2905c3bf075548260c98ed2953b2a74903c29d1c2d48068df8ad4a3db48048f65205829e47747214ed384b205d47698e06a407119c2318b0aa4031c3c12391c08f9f1f3c22051d18b862c642b991d09acb13ac6b251ff8ec61e3c8fec3331ca30fe472851d395f2474c8e551fba3ba2be28fcc3591e233c4418451f781c235228fac29d1d4547ce68981cb03ea05ca8f8c3091b4e0cc26a4c56b002a35228f7c0151b5947b657d91dd829e0bcc8ee84429bfb0c2c3a987571a3235141998dfd088143e61dc83b709d60fe487c51eb832239840b991e983a23da28f3c7390f6e44ba8f2c3591c813f9e27e8fb11fce35d28cbc7630e5a465a8f1c46715b1478628d855e9ee71cb47b94f83829e0bcc7bf8f831a8d477e39e8442a3bb1e1c695913f0615476e57f91bf16314766014837b069d11f618583a1088911ee23e855908f5475e1238d350f4647566cd85d51db94746588819306b247448e9c1f51e6d4746179863f02e61d0c8e7c7630e5a44428e6c1590c4e16928e5c3591eb237fc18451bf8b860efc7bf45c9a3921724896c30b0eb61d5c39c87b7225a056a2e4c5cd0b92056c8df8630a393053c1798d370f723dfc3db87390c6217540ad51c7a32a1ee28e2cab7157a2b0c0a88768a38713b46a3513f873e0e8c89f51c18b9a17240ad8edd237f1edc39a476985e6170c1df8768a37b07d47ac4b1d85e62b3c56d8ad30b8a0d647994b03960617142e08afa96072c0c2e18b1ca37705448dcc4ed0b8a351a57acaf50b822bba8dbc19306b23e4a261c5731e2e2b041fc84c2a01340241dc51b586b606447c95149a2920c22818c1e3206146ce1ee855ea36307d41de8d111bfe0c2a8d7c1cd03c60bba8d6d0331ae946ae27e8fb122b60f7475451a99e2e161a8d3c5550a0546961db91a39aea0ef4275900ca343351c7bf919f89d60ef41dc519d88ce091c1798d370f723dfc38f8739077a37660778d9b025e37628cdc48b2333110c3c487871a3234ac8cbc30b1f3e0cca848cd75076e13ac1de9090910b221c44247d980c61f62721c2f91c8539f61798e7c8e3300c438c45b78ada16da68fc0631a3d3abe2c58eaea32315fc8c84f5d833a3d720f6c42f03d9447617d911c9b7b160c6de508385f6420a834c2cf20d1420617d9080a0570dac8154ff58c3a3fd28bdc14f0ded36e61798db8a2f310a48bd420b8c2245e205fc20b017d465617a9132a20f0f5c883501383f6404a7ead1371fa9408e8118f06822315dc088500f83ee403a7c2c0151f093a062c08e808f9b10643e6518185ea38228acc57d230144e62c49158a23700b489c51158b06446a0dfc61f1e6906f60df82ed0379443e1c0910ea19f0024867468183c24452268c4d10d013de60708f78a203184c8804fcd8a7a3f327edc6131fb51e7e014879e84e300c4138517181be45c28b5c57f22d51b1616986c4820f0b5c083463d89be18f282dc59320b518ce2c586329ebf164c7af50d985ea43626c1c4e31b053ed61468fb4a1130bec8444fd189b23f427dfc43b1f7d3a2e2be8e8aa007038c8014fb9851a3ee27e1c5291f8534a630f8d289e171614785426180620982751c61f1d4501fe293807e9bef14b46fb4e4188c23b342448e40a32713ac240845ca32307840b4816f0012005c0e581790475463e1b183088333061c0c4819b033241728c6c2890251462e21780d8a3130c2c1de83b90fea2af28c3c2bd230b149436a518385fa164c2b8518187ae374a38cc26922fe438438c517f84d2037c38c823f22fb0ab412a517b8ab6157421583230642160423c517988e211640048d8aa2ef0a4488c515d8e92073238cc0df0475142628883cc817f109c05f871922b9141e28485530a0d45d62328d46a2e7124c19842718b2209c40c451718c3209b411d516f8c26192a686c2e905d634328b6c51f0da51aae15986ab0da545ae00d81f102d545a62b383cf0646459e21583b68d8b1abc2a086e48a3314643624dc98416109c6e4516583c207228b1c7a30c6145860f081cca2bf185c255845ca2bb082c2fb515b87be0ee28acc5750d0a16d23cac4891e811c5e2e087168e1b07d401780b08cc7198c2b8453b8dae1ada165c53b059512663868795093118e631c869aa2af0f6400e8f610772431c8aacd950645454e13d8272a2a31224737514fa2661d94197514d801a13f47d884550a46452e868855ea2931d4c3ab8d191a8a0cbc6fe8444a28f08340f951458a4204e28a1c00d069a0d441a98481219530562328c149faf14847eb514181be15340a482e305ca0b5c1688255047144fe37a8444a27b0a440e650a7a262429a3d7c2f506b21eba89dc28509c204b289cc1fd0309041e083854902913a9e06c8ea701b518f6143863d0d3544de10b80dc88eb11cc23a855ea26b0f5c1dc513382a20012898c34f08560d42897c14f1b36091c2b2912d8b9618c2895c12709b6138422a4f438c1a3d32196cf43065944a61dc84291ae9449e30786c70d6d449600c8320a24714741f951218f4a1cc288fc42d0c113ce61b88f38a23b14746e284312105446e12886130c9944660ff81f905dd38ee00e8e3aa22f1914143864c9ba3))) (q (q (ReplayFast.packedGroup 6 0x2bd60a7801523391a0e1ac82f31e6512162619211028a0904562814f01c60bcc57a8485091f2c647f38b250b823dfc2df8d371a6a1f143fc815b0ba617542ec4485828a09048da83030b0e165c2e4896d23ee2a542a5814f05e63dfc2df85651a6a34ac3d1919702b20c24317863109261214247818f06aa1a0c28a8f7495eb2b6456a8fe724a62b6a568cd2b0f460c2c31883bd0d7a3ec456544c3a406130a397c14f05e62b6457f8b1123a2064c3974acd9c3a0cba261c14504820bcc57a857309862b4455d8acd15d62ba4576814f03263d4e6dc81590e6e34d43c785bf073e1112568c4c30ae609045628f5315a246dc5824f538ae6090458e91b723a6488458ac5c5240e2c5258ec14f240e2c72261c5730482456c27584c31ea62b4458291b715d53d4e1208a93159a2bb40c98f9702b12a4e2b5919b200e0d641ad8a9323de25aa261d15b09d62afc55d8f53098544b68e491c1225948be16a8ee495eb051457a91c5245e2c1c8df8af6a45f09043f891ab236a49142b5896d15f600547c18dad245a477257ac145048249cc5628af515b22c2c57991b5233625c46a48a9895eb05145848241158a49bc9398af5245e2b5a937d1e715dd48be8da91e7245a35244b651e785e648bc185875b0eae1cb48f34af5958a0904937829d15ea2c1c9298b0c95eb053c8d0919915e949ce114926ea4e300241208d351a56056c18581d1077a0ee43d4808ea4df07340e782b503b209541728200828b488c0a2526da18a17b2935c765066149a616682eea3670f4c8d95267880e12946e8526588ce25c2931c2cd24c92c4e2b4856724c525ce589918f12e549961678f06a49f1ab492750af8bda023c15990aea4c7126c8688458a49f0acc36951ed852e47b24b1ca9915262a6c4b18fe5832e4322121cd7522523f920a2c145249e090a930c5530aaa11fa92fc55b0aba11fa92ec027030d496e01381a5030d49662a18146a4af0d6424991f0a4ab09fc09452538b824722928c0890576022a923c459248e1172927c56901c63a8c11d825b059a47b2926cb17163e46fc8e4854b15f9492e10880daa49339e42de52478a3611fa738d03105de07dc738523d85ba1b9291ac51f0d9d48ce07181bf08b6135423f8553098147b614891ed03ee0bba915c42f082947b614881cb03b20bba8ebc567039e072c0c28189034e404480c4f3b81c648aa0a2c24323da05145844ef78f6e18ba0a2cb1f158a0c0c23d8035029e0c0c17985690ace05142c3824723ae1d6c3ab872d0e7235143db856502b2110c22286310c5e062c24084eb0d761a8c0c2818720b63ff41358947210e166c3588b14828b159c2b487190ae6051477b9242828b15cc2b385690e320bcc79d875b0eae1cb439c8d450f6e091c8978443152a05142468b1a9e77091c79d51d7806a159c1858309077a0d4c7af834d0902475c3c38442a3af159c69a87a302b2056c318818b03a21aec0c28ffd0bd93bde2b985690ace091c77b875b0eae1c8c6a280ed0886045c240848d028a47644b94ef7848e00d4185830906a63d7c24084430f0e1c748eb80ed002a06a477b4f3b8ae600d42b3830b06120ef41a983b9076e13ac2008f3b0e6e1f6c0ac862f031619ec0c28f090b79475e38e824701da475c08b896ca3db47b458451fb87f247e2803d007061147b658f8243158a48d457891ed1a9648ca54eca91247a13b454e4d4b829e122c85d8f7b1a9647ea8f6c5690ace15cc8f68719248549168df8afca4872a448df8a94a3db053c24591ed1ef549068868787247f34d469587a302b20c242cf862ea47b2a4c8868d4b86b2352a91ad23515e148ee396878f24730c2c8cf8444a46f466c54b52358486466c919c5690ace1c6454b523186161d5c6a290baa45f0ef41dc84eb088a3e6c3c385d51ec9051613582391286051407c8928a45b2bbc2458a94a45709ac11d43c58916110c3c487871a3234ac1e283308ea30bcc2e187511c7148a60d48058a44f0a2c34d4243a446090a912c2110401488e2338b1ea403053c3dc87392401484e2338ac6a403064473091e90c7d46ae9008ace8487484c1218ac515ae2bf48d585c523ea2c8a8d5cb1f029e0bcc8d58573161e064c3dc92158e723d528d5d1bf162d1fc657491bf15dd1c06071823a878b0d6456085730fea2b0a121d213158a090c1e292170a972c5c2e08b2309fa48521e2cad70486053c1798567163e15947bf87b90e5a0ef439c830907720edc1a984f109ee10042af849b069e00a44b781911ea9090e12183c5164617049088b16878b15a48d584fd1aea44a42a584148487053c1798b1f15e234dc2b28f7f0f6e1d8c3969197077a0c24264832b1f62107c1ad8359164625bc58791f70ae62a5c58b9181091e47241e286bd0e02090c31587f10d05484e9098ac516122bf47c185c50b862c8c9038b16a44315cc7c191d29ef73e0c721848b15d10e862b287b90e5a3dec18583a10ff9486612382f31a6e15943dc91c90f6e1cb439c8b070c5e0c2490c8f54a43f13d41dc521d80660ddc251834ea4371cdc0ac521395ae2b149098b08a433167c2b98b04a42f15cc78b840122b60f7c70b81e71e6e3ea47d782010bda439c175916ca427484c2b9915b161e13ac2228789237b3cdc68991bca4272c7c0a891a10606161c58b92130b822c8c90ad0310ad2) (ReplayFast.packedGroup 6 0x2b144a480df073615d42bd814f157e2af4577875115d12afe2319242957b118c6a54abb88c62a761ac8a8f8612369c4b54a8d8ba6168a4b7c3590326472c8f48ea092d7122c19849499292160457280e316122bc423180df246d252655d8949045207324a4cabb01c6037c1cd8a8d029e00244b582e9028a25bc04783d907be35dc23d8add15ce2b7c5478ae3153a1194123848b1292172c721496b8f5225aa55dc0e301be0e6c546800903a22a747b083d9157345e485883b8953b2b745738adf151e122c7184a8d958e2ae455f8abb151a0f64245846521f125ae1cd80df01c6002412a896b028a25bc04783d907be35dc23d8ab915ba2b9c56f8a8f15c6053c2458465048e390c49a85cb129125ae12a81d90ad22adc1778a9d0471021609c808512d52ade14b82ee92e7118c8cd496f827201ec4b5c5210771259e092812909ca015a4b1c4d508ed1ea60f1913c8a97154c2ac84ba828b021c045852b0271040e0a2839b0a96040a397c53f1e19152e2b3803521c23ccc12a410387360514120854b0206484c8f1872f12cd040e0a2839b0a96040c071824112c61ea4565896a92db12b41a7496b8ae625ac7c9896f12cf15cc58747a98a96053c2b9824105e62b645699217247e259c5674103a40605141cd87a90a9615cc120896312da053c2b9824105e6040c4b58f931b72056439b8d350f1e16fc4b9839f156e25be1b1896e956f15cc2228b0492e72be41b189688207053c2b9824105e600a40818973157a2adc1d486e8957b159c57f8af715f2064c91f8f930f0e3ada4b9c24112e6171455b8787088a481c5864ab7848234d40ac8193162925ce57f8af724822be2081cacb005200540a7824105e6159c2df8d351a560564184818b06a601641a78285020525b60a782f315b22b3c569923f12cf16fc2e2920715b5258e0a2839b0a9615cc2e38ab7158225b44b1896692db06541b1918f0ea61c1c3d28045017e168a4b1cacb0452385a3d4d2030a9615cc8ad8f1708020f7c1208567158a2b5c4b687a912d63e4c0ac83530e621cdc689872d0f1e2af41a7803302ea095c561896304b225ca561c5690ace19e4362823e957b456c275848108822c224b5c193032225aa3d4c0090f523eaa4b6d15b09d62b2c9388787088a2c222a5c96d01c6152c2b4845f15a2116424084ab095a2af456591e305e649947998b111606480255ec2f3156e2b0c55e8ac9151a05442e183bf04b216fc69b87b91a561ca437e830702ea2b2c07e804112cd2b46071856908b2126c252845b09e22a668d9855f08020eda2a5c96d0482152c92691c492e309b4087454b92da038c1208a9915a209040718acb029e0c0c2c382f312e2152c2df49719a6a34ac4b8815b02b20c2433d81d103160d4c2de81cb04262c62568cad90b922b52565c56b1e8d2a661798ab7158e2b0c0a88fe715a22b2c2e085be92db480c707824105e62a648e2814f235617245838afb1eea25b40c88f529eeb0c0c2c3856723b212041208a990b922bec9028b069c1f480c70749719a6a1e8c0ac862f032225c2707cac50606161c1208f3304aa0b941768283050e2c643ad873902b607447074f1388520fb258ec219043e022a58cc30b06120ef41a99249076d2bce2b48aeb852e08fc54ec2d5039d2a4e6ba83b70a7a14742814485880e46ca1cdc1450736121238cc2870d350e6e911839a891f0d8c54e439b8736123c54983030e312a760cb8f928e33385c15681e71f5e038c2b485670e323dd412a8223163a0a1c93086e51e1a19c49194a93a422123e2478a931533476c5634a93891e0e6c0718a930482172458b4a938ad2090455e8ac3077e0c2c3ab87b71eea18c435e8aca8bb30ab4694448f8bb20e6c0a780e304820bcc247814f0ace2a4c87080070a9646723ebc4d508fd176618185870736038c1208ac715863f9c56586bd0b8218c43ed87d70e5a1e9c3fb830915260d4c2ec81a7050e17c42de439ba4060e6a54ac7090e6d2a4e2b491ed039a08fc0e782631dc9130e1db853f0a050e6e1cd8af0878b48fc2df439b898615cc54985690ace1c641e2814f152a2c2c5828f9715ee0d6490c83a7073639f254acd4b15390f1655f8abd078a2a32261ca9309862a4c2b485670e322bac5858aff16322a5454c4aeb9526159c2b4871915d62bcc584418384d6060a579c5670ad21c64120814f0b92490c57d922d23ba3dea576c567001a08a487081cd056a0952575cabf157a2b0c5468a95877e3c4a549ca9522b613ac78b83f90ae609045498abb15e62bac9208aec95272a4c7cbd1f9160939c62ad8414952b2c7c1208a9515762bac8968aee952b39c412085690ace1c642e48b0723362a52799c2b520a939c61818587157e2b0c7388f33159615a47bad03104aa0a7412d823e9e6709042b486bd1dba1f6c3c790bb151a09848bf4e718482159c00690e11e662b2c2b391d703f639c2799c6bd1f363b7427587db0e5a4622242d22309092c76071845908b614f40f38e17055a45b42828fad0a4217b4047808d002a0e42353c6bd0d4d2bd60ad85dd0fe31e9c399472f832605648de8730890b121457844c38fe22aea242c4c3028a09042428ac51e6615cc3978b1d236e46d48e9896b162a2bd2799c24123b646ac8da85c912da2bd4581903116212c9616a8d289623095414e827b1a51)) (q (ReplayFast.packedGroup 6 0xefc4b34b0f88ce33d2578cccd16be091c08b897918da15dc6638ad786be3c74568497986b642e24bbc0e3131524760e883eb853a0732043c569228204bc06f80e3010e2b5a02ecadb07d60fe409780df00ba15d42c08ad512ee25e448e497d877e0eb24bcc48b15e225e45d9497792ea0cb62458985131a118c1ac832c80bb0fac1fc812f01be038c56b89770aee25f4587814f16220bd459a8b330b860d7c02e4b1196c22d9c0cb835f159a3d52587c97f17d62bc65688f1b158925f64ba814f091625f455ec98f157a264a4bec9c508ca1bba4bbc0df12ee25f448ec91d165525f64be89b1977225fe08b8465048e42ec80a80ec92fb122c4bcc35b08c60cb24bbc9b1029e00244be897712fe25e42e1919c93632614245898f1dc226221f5c3f9025e0fac2c0857b15aa26045c3891d88c61c6a1f5cadb07d604bc06f80e300122b5c5c3898122f215dc20789b10aaa15141878127164e122c5c7835f022e24724d8d1791582103c2aa847913612b5e00680c300122b548bc8ac1081e3f642aa830f0d6b3e142f1d18d00ad0fae0978ad6810f15cc09780df001a00242b480c301622bc42f183eb028a021c17482b7205a08e468686b495e32b047ec4ad7860630541fc8adb0e362b5a56dc00903ce385c79b8291015a051256bc98115ab2b047898fd89583154c2ad840e92cf091c23380ed216e0c2a35ac96700a504be35a812f01c632ba54ac19715a2274e54a8f54929334d46cd471b86b63c4235ac12f1582037c071800d0d6a1c6c7b08d75076e2b545a683dd0a06150c70d80b9016630dc0fa80bb018626b40c8811702e6359c021471b8d6a04bc071871b0b0231fa38dc403161e102c07180090e3625242cb8ad70b0e0ee42818b150ab2483406189b187260c824a4c403161e1c6c1fc86b505ea04bc560814f01be038c4d88b1912921ec468c8e0916da15dc5a6494981c604bc35a8403161e1c6c4d8856922822b044a48ad715b60ee24a4c0e308062c3c58c840b05ea15dc4a48c3715b648041dc8b11135926c6641857719e11ad60978ac101c6003418186b51e2e35d41db8ad5077a0f743ce85030aaa150c23b8e1b0166030c03e81cd045226c42ba86490cf633b41ac8e9f0ea61e942d289a38326065c4d149b181c626c458c8af09363038c67d46b585ea04bc560814f01be038c1fc8403161e26c435a8b4119f62c644e987b11a3246045b849d386b2102c1fc80df01c600242b48567065e1d7469a8d2b1d3e0ef41dc8503162a152c29080c3015a023c0e781d1045e1b1471b867913a52d062ba80e319d92c5607180090766140c29080889363100c58783030b0e165c4d84b0f801215cc1ef81e71c2e3ea485749b193620fe4181812f1582038c2c38b0f162a2c662e08cf2962b0bd40a780df01c600243d8919d1a3246045b94b11962246ca587c0e319e61a7420585c115b62c3c1dc4b11801a002406183890162015c0ff81f9036e45dc8d74b0f87f20bd40a780e3001215a42b387b1233a346467e8333236612043438b038cea19bc133903a95e333dc2338f7e95b71a7420580df01c600242b485670766140c2a58521011202b40e7822f0d8a19e467c49b1825e038c56d857307be456c67884f513612b6e09780e319f61c6e004856920620a746b981cd015a021404483b31aee1ada097c12f0e362b6c2c08c6495b72b6c5634ad5876e2b546ba4adb95821c6c097857b15b62bc457dc5c119752bc60a7846323412bbe1358e1495b71c6c56d812e95cf118c571c19715bf045c1b1918f209e011a56dc57b19861ad60049031053a35cc0e680ad010a02241ee83b30d691c6e097871b15812b3e0068ace95b33db42ed4ad186be065c8234ac589160cca38dc581176e037c2ba857b029e118c8cd91a10e3613ac1dc83bd0e1e12245bd8b810b822b445c1471b88c6401c1ac8b76825f2b04097871b15ae2b1465f4ad787b20f7c2c34ac588ca0ee427584450f0e1c7469a8ac38012091c6ec471b825e2b042bb8c650ae61c6a4d8c009206235cc09c80ad01111c6e2318cbf048e172465d412f958204bc38d80df158626c45628b7e936326c41fc858716a6456c2458d649587037c004824708ca2b0c1ec83b909d611143c3871d1a6a3762561c4650b0e0f7c5618b5093633d848d4471b825e037c181858722b613ac1ef8463221a1e1c69a8d2b06120d6c1ac919b16f225ec6cd81d10e3504be56b8ad91aea13ac2bb857305f2037c0048c95048e119422287870f1e1c7469a87a301de03b46cd912f025e07445a78087022e030c4d84ad589f62b5256cc0df0aee32541fc846516a21bbe24586ef21752b5606f800d15a92b5e2b980df08c6466c5bd846316fe091c8f34ac195822b4a56ac29d1ae607fc0e6814900fa02ca4a4c00d12912b4e0718c2e95832b0460e46eb8dd6463a568d031053a35cc8809118959f030c6988ac9959e02ca560cac10b0215d45648c12959f0b6c0a44ac988c6037c8cd91a523f62d02563c46323492b0660e80df15822d0c5628587182a0f7c5614ac589163d841ec83f91aca0ee2561c48b21f12b06560857718252b062bb8c1523362afe06f8b42929307f48eb439b81c62aa41cd89490b022a8a4a4caa5073625242be8aa29293252456280df1516053c2458aad154e2ac455ec5c308ca390a1cdc0e31552) (q (ReplayFast.packedGroup 6 0x2ee42bd8bb48ef71d9c3bd4ad795ae16042bb857d1a0140e60428c72a05b40e42bc902ca0732e3c2ba8b94a05b160c5f54cffa0a20512618d0bb0f1234646188c3386b225aa618c5730afe30c254ecc330af22a7467f502986b2122c15d8d1d07521eba68ec2f51a3a25aa80acbd30af62f5a803cbd30ae62f426d2c2f51b493f660428c249f3733345b38abb19ad1da62308768954f0bd42e183bf1b491e9e553899d173d021607180848deb1e9c2bf86f49e3b160c78e4dfd9bfa160450e4b6d81be2db2564cac901693e5e2a68d74810b02145ef4b6f81be2dba7c8c5810af6290a7bdcb390aea2cca7bac0df16612dfe5bf8b409edb15340a44f538aee2fa27a3cf471482160453b4f478aea15dc5234f1b9e3615cc2ba8bf29e372fac2bd8be69c632f6c2ba8be095ab038c5074085957a38c404285790aee2e1c04285770aea15cc71882f515aa2ed456c8bb88deb16145da40859c621bd4042857f0afa2e1a042cf1b0dea0214718843f001a00245c985851766119485d86ef0f120fe468c8d75076e25ac28e83f706a60d7c2ab8435130a140c02b816107d53c6e78d86f51c622e542c28bb89e4328242c28a049bfb291c2c28a268deb3c6c71882f5029e3c842be8ad51bfa2ecc5dc8b4108ca383c85d805f0de93c8678d8567001a2b5439b8f211e8e3d4c5f98b411eaa366c5d1818b03a2061c11781cc9ea7355c5fc4f4797d6355c5f34f2195aa3c6c04282f51e422b645094f21810a285a56cc7db0e6e2b6278ec58118253c6e7188581176d37f67188dfc9e27118485d4e319c6215e42b9857512e6037c2318b39164e172459a4ebf81be2a2c4ce8b289c6325cc2318e311d43037c5994e3186b245226abc1d31b350ac64b58d57217504d609a82b1207137ce10d918a80a7014c6f980589c1f2e6c4ce8aa29bfb02145224dd9970a267454f4d778432182a6b2cd51000a0ef43c88ebf0771352e4f8857d13f534c623290ba9a1b11848204b759c8a2dd264cc4fd1ae92dfe1ac87630e5a2dfa642c7431a21023e2b98f1722b6079c70b8f370a7e3ff404790e70a0531d623385c9848e1722637c467048e494a042c0e3010a2f7a61bcf2102b1303e1ac87650eb62dfe1978f9f1d3d2de6235845496ef19ec2d243dd8b0a160c64a408f80120f741dc8521011d1d36275874d0c612d4e0c9815895af2b5c647857319112b5e2ba857b19090216042858507b20ee47b0832900ba14fc21f800915ad2d3e00481df001a08bc1488145033248925a1c5c1193102160428bb69683064c39b874315cf055c8f48f5895b311948974ad7812204ba56ac48b0ec61e3c7288ac4810b118c56383f923f2037c4b980850af22dda567c26b1f210216194805d0122021418183bd07be2b3c06f8ad5182a0c2c3ab8d4521762c9a56ac0df08c60c2c3ad87570e721edc9188b3516723a146cd891d16792b3e1de857501be2b3a568c46322912b3e56783070ea634644b58b36959f0d64599848b08c637f254ac24102b12a363b2879123f90aee24582bb12d5272e08a80ec933b159c4bfc1fd1c2a446c81487d092fb06140c4827d0385259e0c98f548fe3065c8e647a7982615f461945d78aca34542df872d0f4e34d456c83068b971fc42ed4085876e0ee429f922b01090aee6ab8446810b00240458089057602121f6c7a70bad0e6e123846507d904be8bc8414810f11146a38f9b0f0e172c7b2405d81c60e6c02e8087025e15d42c08bc11712261c06f8bad165a2b9c5e1412f81c604bc5e0432da2f6486a097c0e301be04bc043832d0aee2e244c38967165925e67178f5492cf045c5e48967178525de08b8967848e11940cb83ed81da442c7aa432d97822e241968987175a2f245968ae7022e2f0c4b38573077e2f12196c9b916b2329462e8117048e1194573896701da327c38f87210ae61cd43ed91d51941021e09780df07da021c2c0857b15a901761cd812f01be038c02e83ed065a25dc2ba85810af62b4c4bc898b17b6053c4e5897d0e0e2b44598497d85ea1d4c376839d209a2ec24bcc9bd16be331c6368cc9032e0d7c56887070e121cc43a987c11c6e2a34183497781c6037c59880e315a625dc4bc857717c22a545ed497998fe045c4bc8be08f9f0d6c80b432d81be0e6c097805d07da25fc2c0857b133a2af406f85750b022b5c19685810aea25f45678bb2865b16042ba832d091615ec2c08985029e118c4c78ec1077e0e943e74ad7965e2b5c4be8acf18dd2b5e4df8abb1355267656b8b27091626744be8b86933b2664770899c95af2cfc4cd897d181d25fe5c98ad712fe2af606f8b369363118c184497f957a25fc4d88577159e2faa4d8c97d13612af6245814f168215f455e4b418916053c0048b41132626148ee919c9683118c23289b495af037c56b8b2e96230d6c578c461151d2b5e4c4897f12fa31d42bb8cd7159f0d7c5688f1b12d525f61ad8463151d1ad626d812687db2b3c2a985570aaa3f6435a830f071615cc1f646b58186003400486b480bb04bc06f80e307f2017457885750b0215ec56a8ad312fa2f6c4e5cad7166125f64de89cb135a25f44e64af180ba0fe409780df01c6021c569897715e22c445984b1586b60cba588c0e315ae2c442bb8bda96232b5c08b80e3162215cc6778c7b12f3091c4bc4b11822e038c5ee8be11762) (ReplayFast.packedGroup 6 0x15fc02e813500c601844ce8102826b04d4162c46300ba053c1798085000a1bdc6b08d5116da1cdc38f83bd07822b0c5054135848a15ec02e813503db07b4231814f05530bcc5ba41ed80020fc209ac063133a2ac2047c72d0f1e11f2043c005227e1ee2034c14f1f190176000805d00d215fc66e406980d234042bf8001155a01a42bf800108c646945b68303087e021c68082f30ace00345a78a13026a017c002815110aa2e8c0f6881b017a01bc4c787d5159e12345fa4069800202142bf8bc480bb0174047806917160174047806908c62db437e8739055215cc5e882770f4d0aa60008cdc8533390c3968eb484ef064c57340699a022a7c2318d01000248ec5b687370e462c5c2bd8573029e0bcc5588aab0206091c0ad923f01de01a4374408f811e2e2c047805d08c6053c00082f30ace00345b68739000a40545e9900700be2b4c7aa8b41141a062c5cf8e17045e061a047cb9300ba10fc23182450af615cc0478303087e021c0a782f3234a48ec5b684010e6e1f6c0028fa900be284450b8b41048e3d54503862f0b362bb44a3424580022fc202ec085048a2efc0428c1d087e0c0c00082990af611ec2b9846300ba15a41f89091048e48ec8a087370fb63d546cd86310c5e07441548277039a072c11782291ffa424c4a18929128e2404162859b1b910fc60428130848b02141228bbe85c3091c91f4245800210fc04282990ae6023c5c4846300020bcc042814f02622f0c1228a0a853302145e24245848e017c91f86e882632f142bd8bc8800300042e1813117a905060068e33075504fe1f58d7303a204ce0fa8f50800304cc0988463010a159c006813f02a200040a083bf060a2a944ce8b9c828305443d3413f8ea204fa081c10313c904fe75f8131010a2efa099c133012204c423185c7087e0c0c0a0858308f604fc5a78bf907e21f1c46483c71419050623181330ace04c4006813f0002053c6188b8a827f3afc099c085026210fc181813f0b0611ec0998091169d04ce23185c706060fc409988c9077e0f1c526413388c63c740998a4c827f02140988eb7177e04ce0318ec0826304c437a8d01155d04c623181310b82158c0488f1d0dea04cc5a78a148267118c5b686fd0e72159c006891d172628545fe8bf907d635cc818857503a207640fa8be902ae056c7ac818b04822e940c3829904b60bba098c463087e0c0c07886f5010e34047bd9091080e3b840a388671eea15e484e8b4f11be2abc231813510aa2db4391813f0282118c5f48a150be617d41e3813302621f5424180f505c20914076491d9726383c6cd891d17f93dee7bd8f818b062fe27bdcee11eeb053c5c94f1d85e60f1c02f8d509dc31bd475fc2f315a6159275bc14f1839383e231923b0fb63a12680c567001a2cba618c3bf06092d3e2b381df2156072c7d78b4e8f8f11842b3800d077e1f1a242c48509f613d454c4b75800a2db25b7c2f31aa11f1e0318305860a12041a7835106a60fe43e34b6d8ace2d360068ad8890b35d424283b8968b12841bc834e965f102483f4ad98f221d6c55f4ad388c6159c006872d0f1e2afe75b8308953b123472147859aea17241db475f8f0a0ffa37ac085178d17261d98ff72066416a1eec4a1069d021e2b3800d241a434423b4085810a021c2c28ec7010a038c06f8b7101be0214043857f166a40ec043808501be15e417a85c3077e38e43968b3306b215943af81511d7d02160718bdf010e16142bf8085191a0214043858509160f7423286ef0b92170c1fe8e4302a2383a2e4c085010e161481c43dd810a0f740434085810e15fc0a9808508c62a72042c0870b0615e40428abb0b9241441df8bd08b93122c21f80f11dc23e6a043c0870b922afa043c5c915a6172404386f508c630c454e45c9810e159c00685c915b2038c06f8b6f0af615f42b98b73169a2db4123846706b246dc1848f93168a1d5c0c581870f6e09ac5ba4ad98b922cbc56c857d1d8d2cbe2e480df001a2b642bd857308c6159c5998b3906b234341238757236e3e4c6a28b29031645440c3826b16752b6604385c901be2cd22e4c5c915af038c5ef45c9a076053c04385c915ae34042c0857d17e52b5e17a84651a621df43778791074e00122e4c5c92076053c81445c9810e40ec2e48ad7029e0ca417a8d310f220014031806100ba28522e4c48b029e3c6c23291dd0ef9021e04380df0b922c9a56ac465088917262e485c301c6021c5c6848b15aa2aec78e8b9508ca1bbc72183fd02a2376256acb8f0aee3b845c345c99fb2021e56a8f7515aa17242c080df029e021417a8b39165e091c23285c31b46021c0e884ed07d62cf256ac08506520bd456c8bd50b862b547c04ad98b921604042904105ea2b645eb4aa785021a6a3b4c2d1029117265538ec71ef617243b48f7581c63dd23b4c14f0ed117267bd808501c6037c2e48b5e9ef7415406f83bf0b863dec1ac8e9f0ebe1cb45a08ebea0ab0214718c0df165d2a9e81d85c3154e038c7188bb0954f2a9c81d814f06520bd41df905108ce354456ac06300c2017456a505189163e1a553caa701c62ec4820903a9a5b0ff469687baa083170c718c14f0efb122c3be4aa7a076053c55380e30ea238c256ccd310f1e2b622e4c4610b9140ee0428bd48efb0bd42b287630f1e2b1422383a50df115463be85509a03))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc3ca85070002067c0a080df097e004418182f308c62af4246870f08861e2468c88df157638245a38e4311ba23a423d83990c2635fc5e84b47970a2f5246fc48d087e141c5df8bcd09da2e144748a9c8fab171465147958282118c56383f90faa1e542f947d5958e0fe4231814105e6123422187891a3238245e3419f833e2e943ea82cb02a2118c0a082f31796122c3878e43227e2f623eac15108c6037c0a087d5168e122446f8e42968f2d748dc8b588fab0544231800d00120bcc12c848d0e1e110c72187890f0e44fc3938d131a5603f40ba8309022a045c0c5835300b22622320c05f13d908d606f8b3323f217ca0cfcac707f2118c06f8141033e08d466086ef170108d655e8463028200340048259091a1bbc22187890f0e1c9c6898d2b01fa05d41848115022e062c1a980591375067e56383f90282037c3ea83bd077213ac5a39005188105060cf814107d635cc106829d08c615b42c9858f046a33745638b6d066e0d042038401210e08046e586b90d660b8c80884eb09ea08e4886855f048209543c386370c821c744e584e88fab1c3c5d4848d1651050621f8235033e2b1c20380df00ca00040068bf102821f541de870f091a2af23eac3b90faa147c28141418282067a66ec00113d6337256fcd131a6a09da11ac23508c601945f88adf17aa2e147c18b92970b17145fe439f900a237c8e14235833e162c2c7859300ca037c1f5829d1ae607440fa8bf115be2e8c6b28463073e2e143c88235088612345ec4b858e721bf45c28d9b02ae2e9c618c19317d50e7e7188d010e7208d623182f30f221d6c3dc910d073e0c2a0cfcc31002200042b882350c2607340e8819e970b2e5c72d8b84833f067c39c8d069acb05440a78b849a0f2fe46cd8b929a032e4c6cd8b38986300046188cdd80ca2fc2618c01103c2433c2b84c1d85e635923eac58b0b1e17bc2f3821920c6447c3ea860884cf099c7ed4c158436036a605c5470dc52f4e2338e449747440c0e74b77843606ea5bac1e707be17aa5b6c4630812468c8634b4f86f20d2a5a6c6c70c992b9e08b80fc95bf00044f54adb8f1e3c9a56cccdd0b8a341a569c3b907b6157a567cbd700c62ac2561c24116ee192a55fc461157d27ae004891d83c241ca46fcb830b8a2d922e5c5cb02ad219e37e873904ed1cf60c984430e7a05d23a8c5470dc91736231923880cb038c5ef875100ca053c23188670b26163c2c5923b241e1cdc55e8bfb091a1c3c2e68157174a064c5f448678ea201940a98001033e1ce47098613123a2fe23a8cbdf17aa01940a787508eab0ddc34685b48cc3396c24691de80cb01945c942cb81be2cea032c0650b262b5c0008661157a123438783c7059605443aa42cb95ae118c3308065157a123422187891a261c9c3c8870f078e0ef42c9800105e61d445ea90c70eaa0b2c7348e5b013a0012330c0650283163c5fd40659726050403286608eab425c5194661974a000446f419f88c62d320a0c06515ae00040088b93033e19842e183bf08c638e43aa87570ee235140a084ed1a9e2012330ce31033f067c1df85c308c638e43aa87710eae35140a084ed000200446a78bfc833f31240008661033e2f42330c4630002003400488671586270c391811715be3b54076406595ae2e4c3308064900b037c59e466182a200040068b2f155e19842318f1c8cc3425c50a42cba12e27aa112c409235a431a032c06515ae38c40a8875080cb2b5c03285c3044901960008011044a15c42e0815105e6118c30c8bd904b212343878443078e1e243c887271a261f840028e691a221984165809d00ca2012561c46315b1251e1b18195231e413c82349438b8233923f7c48d0fdd24a60088d4e844b0544112490183be05ba14cc6850cdd0896231800d05e60a642b2419f801a00240cf8187044a05b246fc2331c25232632591870c8d219e8308f19033a3d5c0c3816d041a0b5442ad0e105dd206e16986e68fe707f481147d58aae157425e834a8f8f193432287a7850e3f3a119c00d0466433c0ee81988edb483422a46f58b822ff22fac19d21e917ce06f8b2c8003037c00045d7848e3912000c001166d120e2b48567096e19d223ec2f3078e074c2eb43f18e3219d21e2c3631cf900060008ad6860b119c123814f05e60f12162ca530ae62942081c3bf0b86040a154c363208d09162af84f908de11520f6c5c3189104d6061814482631034202855e810f00342b38351226215a404341038e5a1dcc3f98306810f101c8a64001848a15fc0008b9280bb15240594001800204d4122857b0afe01740438461026201840478ba502062d042b980850ace2f0c5088adb228504c61628087800204d412285730af601742b3800d03da01840438beb174e2ac450b846315b62d047b9834c810f02145e4400180021184154805d00c604d4122857f010e05445c2408785e6021c6a84001848a15fc2bd82a9026a302c0a8805d00c6000418182f3000a305409842a980ba018c179814f000a1e441548461088a35441cf8f828553017403181ec826302145b68130826b09142bf805d02e204d415480631bb10aa609a824500ba0fc423e84610ae615fc2b3800d0012450c15483f90ac61db48118305140a430c1de8e1703ce42ba23ec135048a15ec2bf8b9487e304d4122857f010a2e2209ac2450af6) (ReplayFast.packedGroup 6 0x1ec60a887b0800b05440024d5382a2354a699c1511a651bc60a886f091ff010447f52238b1e1e4a73ec1511cf9488617f8d208def054437b4b6f82a22dba82fc03320bd30762bc8c1ca43b186411d521b842a070290cd0891b060dbc38c90529d87184c761521786e20dbc0e052138512370a907c4e1024d48162918478a407066c1249052a3f715dc2dd51f98a8a12f20bec56d02fa08ea7fcc35f0b4a3fe419851f784a2160c8b743ad8b0a007c0d583ad00b5440630f80e305a244028f6d1d30251479e849805a8bb309ac2ec8e68830716440c151e38b2209ac8ec51df8da21b5c27985252331477634c8fcf09be11623dfc7b70f7d476e1758254a3b3061c1078188a3af1b44851814f0da937e63738df90a8e06fa8eac2850e01474e26d84e108b1474627092549a1f18646879153239b136438c51cb843603726d7c5791b5d472626a85250abd471616a82cf05ca0b8c12a8613047d051e16b810f028d470e15c86d2a38344b40a4814b1d0700ac08744cd804a04221b4c4771d0611e2060c4cd007e167c1b480c085270a4c7f051bd977e2f048dbc4ed179941ce2bf816a9ff7159c2f34f11859a09ca770c58502d51e0603d906e8e8f10ec839442183be071a1e6c1d7035605aa1d6c21702d5053e237904080d70bd40c9814f06b20eb47fd91b7065e3c443ae8d190a2234d40ac82a11dc201ac1e683a30f610f362108205079a1e040eac74703a946de1d685d31ff51d160ca835f0e8946d613d9268a1ab0be437b400f8c2615bc008800f21a9359e13d83eb245e35ca280c6c7224e1acc2a0851b0a010aa674b81951ace0aa28d7c613047946ae2c58570928f119c4a34d6b8a3615042af4387832235ac0ac41b581a606d41c3805aa3532ef45d884ed175d469e5cc8b8d09da2e2a8d1c26304d205228d0c2ef04b64122708c2ff0fa22674708509da296105280ec2972039414e00f90528333066484e519d988e30d41e38a2ca33741e400951998c3e038c22d5007a41a401a8cbc42d1e11463628e83b30a09450e124825f0e013dd628e850482a3450c7ba819902a14626128858302d1436e86d917fa276043288ed11d0a0d43e600a8f62a033178476b422ba03241d20ccc2970522403c177825b052e0a4480782ef033609240cc85670ada08ec004816c83330a5c1488199000e43e42b4822b20f205b40e2819b203543e61488199001a0a5c11d824921f1454e30c826b0b2219e28a7cd2922a63a8a8a6c2bd2279450e0e791431ee9452628d91a708f1450e0a881fb03ee427485782eea13b092412d909ca2830b54875512f84ba0a14084415182a22e92896c0df02914476281910b8a3a0eda881c25d046d440616b823ea1f3403c1774f6d81623db405a50eb9dca0732380c61f0e01439e7999118a19f0a5c0e750b9805a060285bc619047d42be1489058a13b08e41198236a123149c09c481b8a8e206a843c03104d20602839c21f01b1418600680071b7b184c128823b1b7a08f282ac705032243ac023504f8c22003422c80070b023dca820c61108b540ee16a821305dd40e62718694a06300cc251812d02111a0e0a78682a05318442388458a02b15b41dc845b08ba148c803c4d50485258e28d844912c53f6628d84d51f3f14f42af4f739ee6362a1d7c06107820eba7cdc4ed0b8a1a927c6d1291b2e35d27c2c27b0502191a7c1d0331ef70f546f28d749ee70c9c819845a9ecb14fc2af4f5d8a8a104a72ace551b153b261b98ec90b693d6e1ec83229e77163c7a14f1d831605a2040c08120dd091630d8244833f009c0cf42338ada08ca696c0631a59021e043903e9e330bd437b4ee185ea453a2dbc5690b6d3abe0198eae9dab0bfc7ad4ec185fe360275fc2ff1a9d1d562c587549d6f009c9144eb585da3d7274dd11d10051ff60a887fc8d4f15d435349eb8afe27aa740c3011eb52d162c78b449cd3185c79d420b8b02082a71cc0231f091f2600c87c89c6718447404e318b164872711c58b23b1383e2e18e9a9a5f0bfc6974e0985fe004a6ffc2fd1a5d37b6024897c9bb31b1c3584dc99bfe463a577c59115dd37060c98f22886f10dc76b4d659f3e0c1a619c58d0352497260ec1b3002e05b2355c1e1039a17ac2f483db0d552cbe17f8dc092e7102471148dd805e2cba0a0c14115791e5624491988e1f1e443ad85cc8beb07447b245638f221d6c23092388563064c54a419fa0c206747ab81d71839050617987950916118c4b981410ac61c3c89f8bd482831e5423182b106b642ec3c48d191866122c078819f0282000421f83031b9212fc721800902a2053c46e847b1aca26345c785f5174135966b28ba49b93067c0008e43002205446f690c1174125ce4b9879487430bcc1d04d65802235926bfc5950ae135962c68d4e9a0f07f46b94d018cf616ea66ec4d50ce931062198b28983b404c1774b5d8b762ca610e860691d31d6c3c8923891bf15648d346a78c1a1a14322439f8b821a9a11ac6190b12384a0cfc0110002067c30c857111be118c0cf823501be16442c488e9073e05445948abb17410e7e5a380df0efa0e7a474ce3115762f4246fc463002200040cf8619046a05042b88591168e2efc5ce8bcd02a2470a11ac19f0002186470985890282118c56383f90f2a1bbc11a479582822f1a0cfc19f17f50e662318c1c833f)) (q (ReplayFast.packedGroup 6 0x162c2bb84ab0c2e0d3c1a48007001a48dc72e845ca3570bf48d55025859a05bc812816c99bb137c66e42998b120a62919d23308854bee25984070695040617d83850032397c0808f62a5f347b4270925523a90e7e2e08d370ff20e7a97bc29d25eb08f48a0823e96eb3cdc5ba8ffd1e2d3ade0048eb725814bce30b845b08b213c424e855ea5e302b492552efa2b63c5c29f83df003a48ec2be91791b7613746c8855e8edf19f43b787b0a28309ec8a081cea5db088c1138eaaa5d7037c1328297046d4b4e96981729e3f164c78f52e9843603523dfc67d0c5a1efc2d24acd86be2b3471b52e79e0a044a972c35b131d3b3e21d84350bd9391e72383591d9d391e7238bc2a5c7074c57a52e194fe15cc53c4ee9a24216924a6c4811dd20c224a5c94b12993dc6019834c96332c6467d4d658ec61cb46b2832e9e9f3a5c7a787430c4e3dc2968c4ad25a11ece1fe87b2a5bf18bc96ec7a30b7d47868f0845ca5b74b645b484ad194d4b6625584af16b14b5e0388e36a5ab085c06a52d381360112968c56908ba00cc8f04d9786a244c46cb4d8f89fa116a208c53f001a001c6c78321064e10ac2b48411259f11642788de4a2bb06fc8039198a16b457411b4f0784d23c1a1e1c2f707861c5a2a7c21121690b7e16f854ea57b135c19a92bc9d6700a46e983711d654b3610880d8a59714fc209514da29a1b42714c5810c223a3a560c46d1c523b8419a83b915813b86190831f0012394e2b4845a9c53115422b85691c5135062bb92371a8243fc003828b1ca6396270cc3271c320c7a6e8c2b305dd0abe157851985360bba155c2ab0a3116c610e85b120c524b61c08d84924f0e342068dd09233177c30349178a86052a072c0e5122e039c49a40e581d6039448c4923825a157c13f8545022504ae14684e70255153e2a781489227148c488c4310abd243621a8ee08d83139c14686968a6714cc360891301f22442360c0f301ea24b2299c927121a03dc491450f8a1e14cc35086c0a593160418f52c78c2e129c22e52c597f62cdc12c8ba4a5870ab416782ee801f163413485750c26003c2b852c19f8a15f489a8d9524754afe234855ea407415c0ee900f203a480c17752bd88560e4a95dc00725730edc921cd9507713b3617a92431d99413e238904ea56f10bc8e552b5a02a44a425680330812101c22b920d21391aa63548d369bc7138c6f14c518d2a0e4c2588350981331440cb8c08873b0bdc3d88d19238e0e741974c8f85ee1be23acc15b0eb20c220a3c14702952c3e6478463161d323e63e8465191d04961428124a56714fc6e84f658b26416c8988f649cbb14fc28d84690262157c6ca8e5ca56315b422c52918216044c270929092db00cc4b652af810a15c2757c58b1b3e12b4757872e8a93150c2a481be9adb34446b680fea55b27ac704452d8342069417742bf8a5a0afc09c52ab88520df419152a98a8a0c8c2148e548e5f1164397845ca54f18442388f72a54b0c0430d8d7c9caf15dc19183e31cad4a8e26a84b8a54313b468b473f80c60ff439f4f739ee6116294fc00b0ae13cae11f823b24c63caa31cc195219116b628d85670abe35ac29f8679251a0d2414085ad0c7147862b383510a7e44c422c8b1323c14a7612b84811c0d4a6e1e783b6a53300bc1a58fd91ae919de1eb857d000e00347e28677064547461eb857d063e0dbc1b6836b220e44d42af851f0bce17bc10c90629d6f10247e2410198663adc08091d0a16f09b485b4ee180fa44da0f5c1eb043a3b8294bc2f3252b0c2c7e9cd2b0b7d37ee06c8dfb1fa54a4e085929184fe04b2947c0e100320dc4256834b069e159c2b6928b1b163de47d6842908d23d923c6c3fd0f1935c62c58d70a51b163c337528b8ace0cdc1914e018b0a3802944c57d1b154a1e00c9220a50b186c22a4d5585f60d246aa83b6a50715c41a38012a503162c72744419c9a1102562d243158949fe17d8792a4fb16443c95239801248e26d7c0171b5d49ee2b98234a4f317042b2527787f2460239fc5c50e7d247e245891e9cef1114197845f1ced49d639c87b89cfb017c1e38e7ca0e7078483952739a261ec2938c2f700c21bda937c61d053a08fa935c29d1a5149a62e18ad8a4cb34d47aa525d8c323752929c45f200549360c881589ed7001c6c54d699ed635a2922d0d50e85247e17c891e990b1bdc64252439a321ec2490c57d0bdd247e91984469213247c48480e9124149060158e08a4630bd4918523b87ae37a291cc31b08b51c562c68e4e814b029438a8172a46f0dbc6c250f18aee43c2919c0050f2148c6002926aa45f0f046a84d33878634ca916c6151e6148ae33e8f4ea453381c3f38d36a44b0cbc00287649f3b0ff41974d5185e6119c6a84e359c6a016a0a8c1511f3943560a890d4874305441d0439982a20e628e3c151238d46e60a891b8878b05441e24a9d82a22a723dac1510f6911f60a8847c8efb05443be4da582a23692691c1511a4534760a88d1c9aa305446a84f1982a23c62375c1510dd51ebe0a887aea2eb05448ba471782a21c5a89fc151227d1be60a886f89a3f054468f4d4782a2351a68bc1511a2d1ece0a887b29c87054472146f382a21bca71fc1511c7d1bb60a886ec8dd305443744d6182a235823dcc1510f7134de0a88d368b7f05442df4d1582a234522b2c1510ac9) (ReplayFast.packedGroup 6 0xbe463f400180022eda67fc00919fd4c8e03186f6988316ec62085b49fbf35d470d8fdf0fa12d765ae85b4a61f13c42af4d7b877e1fd4183845f06a635ea982c6470c9a137c7874f298cfa3ca47035263a4c608fa818c0332062044a4d7c4dd1ad51eae29f8913135e14741d987aa924f083410881448f43244c18687a1005e249a97dc51b21a23d9297cc23d204a487295ad1791cc90f1603083c107894a660cb8158924f155c493526981c24ad22d6c5690b59489617a92248a0314045a6517fa2fe1c02604c1531811389e2e18e268f67018c3d949098c3e4be2072c0e5121135062c58d409a1f102494c442584d6343a060c42501811bae17986ea9b7736ec3f251f9a4d247e2195c5350655420e00c9082a417170c9054f65806a3d92897c0df225d07c62c281f0923310cc48c4d8985063622968c56b26454abe01293248533183414c4e2988e238a2956c03325f524762bf891c9b1f186c6c752ab80224aba947c681255949a62bb92aa9a7b15f469e524f80524a3a0f5c01f03d5471e1cb92689eb700747ad518d8a7e46321e6c01707990ade15982b6a27f185c98750b78a3a4c1281bc0e125a1244e26e89129dfb147c9274d8d81be42da5a2c58d206d18b60148b4489970bdc89f442385ea471a163c2f51c0e391433e8efd0c5a196c2d284230a260b1c26583330b7e14e434f8d8ca2d719d42a3867083e33a2c1f481f122d616c42f5538583ee3e9a60ac439009e3052861d0c30ea936ee00f85851b7637c42f7517f804a00ac801902122fd4e0e24587aea70300a400b8e08980b007c6028f0aa4670be49195377801a002448dc58b12353bee0068009017202cc77d93771df14dfe9af8fd8a66313642af4efb801a4cc477d537d828230ea9bdc68f05dd4de60e98e608f97084483842098846167410487cb06c94c7671e85ee9d4f10ec98e44a18942157a3a5c74b0bed02ae0558ea6a6ef10d4191537589f21e2a9b9d2731a754dc616e82cf0d654dbe2a182d102954db635b85410d653b9684586e69b1308546c44b4d969a0fac307857b0d8e19141438ee49f3f08643044ee5856a076c177829b0d66073c16e8ee49b0f14747cf47b585f21ed24d7c51d0a7e361a4cfc28d135e064c4cf51398a7e13d4200855e9af71a9c6bd9138a6d7163c25583489ceb39d49a25083870637142708054a10334e41e783d5210642046ba536981c609b485b84af26cf1b149b253499cd209ac2c89348a6cb1c0430f81bf20064d3c33c85890c794c9e29e84c10ab214128fad26b1ace47d2953c2fd244548ee0199130a1a7092c869509d87ae15f491d84dd064d1db6006800926020d3a043c58f05fe185c2558571010e2c0c6f184f10ed9378e25584070802163c2af8de309be0d3c00692f2a03310cc80c4abf8e5a1e3c55f509b8c2e117233bc8dd0cee4a6c89a91071f8a474428d909c9db3016c1428ed883d30bbc0f481ab8356059a834c57f1c2e41a479b501fa2d211d41934d5389be24b2608c75b0e721d4c689817502b21c9612b8724980b41cc2d8909a933324348e5843906451d5601a859303091a1e2c5836f0aee16d43aa868709be3502364c6c70d920fca48dc36f264d240e2768d5291ff0bd437c450f8b024a9a273c2db203d0ffe212850e86570cac20d83fe851b26646088195180900fe273828d0d3100ee01d88ff120500ee01f803b123530269b28c0913494d960c890a38326275a15bc6ad2145020615b80808c0f10ec10f8606a6c70384018861f04d24d869a4823aa6bf155c2ae84ba9b4f3a7c6d38e4a8de70184379535d848e39140c992150fb9323e0308c8e9caf007472b535b880a00bc1b5834aa6b30f3c2af535786b2405a9aad0390d2a11a46c54b4d8c1e15ec5a65353832630da9a8c4df0c7a3c3c11d534f9a524d363628672a697001c29f854301713ede17c85be9bb3183c6ec4eaf9f6e12dc2c78617261e3f2407092d11ef239747574ac585f22b129a4d2631a514d1e27b915ca08311c4820534585ea159294dc40125354d0e883847508063f129a0cec31e1e47da8f0c56923c14cfe33a867105a61d42931d1d9031243849614855855a00d42c9926323b2215299ec0e3095a00cc9489002a677117422d9339894a4cde236855ea5bb4b747224fd787aa0f3c203902b0b1e0f742af408981123f5c04553359006371421883f2a46f007c91b53338ace15b43255331885610e4059463b8ad2159c33a863b04754cbe734826b047e1b14687532d800215a4995c359129a392a994c403076d4c9e2bb834f069a4aac8fcc5772601429e1a791f906993abe01990d1214e44c46cf80e11d5e3de44b9926709e2427291cc58108e2184418f92391b154c96070849f0242043a950c5c525414c8e0428012a5e310bc9784725848243b2382c7050e491fae4c483bf131d1cae39587eaa6431644916531f8a7a14123d9c3bf0f654c7621a85eaa637038c6de5319835a05aa98bd15117754c561248ee4a627018c78c510b8a864c4c2818507015e442a989c5431e094c4630e92f6a61f0024003858f09564c3622e930b88b2452e1a891310a7e146c8a553098c2e12ac923530789ca13842ae8559064a0fba8dac2ad23694c1629f84290abd4c0e2718696a603151472a52ff8aee00647118e5f1ba618cc26a85230a8a4aac2af52fd86de))) (q (q (ReplayFast.packedGroup 6 0x16be1ac859708c22bc400085692716280413592630476009c12085ae8bef0aec1ae81d5000215a45298a59149e15ec2be826b14ae28ec931823b08c2009c120848f12ad0aee1ae81d50576294c527857b0afa4e2c52b8a3b13e619f4230848d1de21e243c387e11a6a197c12b892a85770d740ea82bb1f22081433e8489271617dc6a58551004e498c12b8e070fd21e3c69842bb86ba07549d08359057639049c589f70cfa0d64578849322e617dc3b0895b0fce009c3e9865e85770d64536938b091227fc6d393831a3a0aec1de83a309d60ee4531435d83aa00042b4856706ba1d5c9d0862b1e3629f452b8a8706b24e2c4ff8493129a369c8f887370f820ef422f845908b614f4260855d23a6135c34f818b032e477c39e8f148d3f00042b4815902ae168c12081d10be208f477e85ec8c570d7450c81d50c561a7a4a6c0010ad21d8c396894d06611fee184848124a51a7e9c589fc8c57284c2b98a750eae282c249835906c3119c8f842a59a561e8c31583090a2a1a7c1b086fb0ff60a92495c0010ad2498c11d802704824a644ab47d384ae498a3abc35d03aa00042b58f912716352c2888a53148629fc2bb849314e619f42fb8d5f12b91cf602d899d259917de0cb8ff8884b009c9a4435d83aa00042b4826b1cd2176411f835d0bee4b1c93584248b5f27e4247894e884b07549d08569000209ac11f856715e61b9499f8425050e16bc17781f7030517de22486c522a50d7650981d50ae615a4000845b274200042b4932e83ab07544aa8f49146215f42bd8a3506ba28bc2fb8a2a8e470f441db45f794520d6451a85690ace119c9ab82470ea61d5c3ac8d190f6e07445e9862f146e19ec7258481200619bc93081cb23ea48f21aeca2b14520d6400084611a1a2a3c3ad875713de1c8c6a2835d004a091c8a88e6f01da28dc240811512e10d765148a2b06b2118454789ef0b2e054c4a981bd071e065c864892b04da28da0eacf4912aa0754529835d1a7516861488fa705dd0d762bd8a570326499439d41d59e92255469d87430ec61cb40ea932d1e92255469d873b1a6a064c7aa8f9083ab25547a48fdd03aa081651f857d14d107567a4895526a6090469d87430f1e075485d8d4b0e7a1224102857d22e229fa102d171149107567a489551a763e449a98dc105421cec3cd81930c4e16942d0835d040a17dc0ea87d29fbb34ec37e82f50a121ee24aac9551e9329ec2b98a1092ab255451940698b8a01a24aac257000215a40c9895514aa3f743988f489fbb1e9468c85690ace0d6472585a5090219ec7ee8675150525567c88257148a00042b4823b047e064c2be82ad0c42054c12a815305da07cc7aa91f30e6115464ae857d12a914d617b93228a2315f452245098eb61d941ac832f06623a7c88883090a6a10642848511098e15429d3ca7b150315ec540522580c60ff491253a58af615cc51b89ef090628aa9d1ca7b0ad6159c2b48f3114494e5e539857714853d8e000856b002e3d8a4f4c06313d13dde00b80011eed417e00093968907000482f8fb509054e862bd8a7aa73f00042b4845b0af615d411e82b70ccd4e760c98259186d3e467c88a7d0afa291a8efc95d0af6257a149c0e323be0ae4149539ba0360a5c3e85233891211949194d5987fa35629ccc48915194e5e25591e0a72b4e2c4fc49e9946226744f446c394ce15cc53442a58c5e18ac15286c2a727095c7a4cf4902b14e4639b874323d54e3e00a8e08a71700c413492628ccf038c30f84590e021924140866723b94bb63ad8e0ea53b00741f183209f0f12347c34ee384823b8c9765263800215a42b3925ba4c608ea0e0c0010ace00d44a0929d23c105ee0bd8349005e162c0148dcb0381465626d8d869ba30b3c6e850e3886a361a832c02b01713af603e8ebc9fd30af42f291469ea709f414187009e9f0904123916f196138367b08403127136260008569048238347a744bb89ae12ea49ac2e7126935b60e5890d016d35862968f14990b00042b4827f050a08ea07fc36320c902866c4823a813f07243a4823c813b0bd404e8d6d01fe3fa439480a11ac1027617a809d0eca0ccc051809f1909027637e9195013a3442569c56704d6250601a91d9000215a479590e1047524f60009156927744a45694939800235347ad8f61126f483426e80858816157a000c085000216145c9474d86da126c1a7430f853a1d32042c085061e2f1a38ecf3909021c7249ac21b1ed9189649a8625127618a44a046258c4e189449e4935927224dc31189349c57156426d8e390649272e2e286f88e3b11941238e6f1c5e1e1c0c5871d13961e7a187ce2b061e064c56b80010b022d043c78abd17f2091c1cd8e6f01ee4d4a717cf551c5e39ba187c30f174938ae7a9800087bb0db41ee4aed8512438a365c3eb053a08e412d826b1d560bbc3658e2a861f4e3c12380e3204607ec0fb80010b0a1604576899d001a159c2be85770c6200245f88bdf155e0c3c031805f17aa28543d483d905de4e2c1dc825b24b6153c044430f85f21bdc00287db0f220c3a9c7c0010b022fe29c6c3e706411d362b4874d08894e2e0008567001a0024190834d1ebe43442268369241a43324a2c5310aa21f32318cfed215a0d32187c4651cde18c42408f5f061e0c4c4a25389885a0eda9c3c05f1ac125e64bc8ad4a64b) (ReplayFast.packedGroup 6 0x3d54014905f0c5a0e8c248819301e2165c0a980010ad2159c39887371a261c8469d8257047e08ec15682410e3219d423d825508ce405c07682ed190a0a0c1a980f3090e0d3402d80ab1249024e19687c30922064c1798363231e168c3f887311a6a1c1c68980451eb21ba404980be87e315f418783a3032615ec2cb80010ad2159c4ad84ab20063d543988d131a76095c11d8cdd07e10cb639c86fd06590e8e5698a2f20be12ac014900308be120a187c30f08c22b4c1d1844509d6110c248918f06160ef41dc895909960e82248c7530eb6344c39c832c8887118456983a3088a13ac6e3848105e600042b4856712a60d8c0cb918f0dd61d4c39687a50aca16941d4867b145a35d49888b0287471e243c38d131a6a34ac196918f12a50c3e1798ad30ace00a455f87370e861f6c2b2832d048e118491f8edd0f0e1114351830f14710cb6000856903264e4c69d42a58ca227bc13693a4834329ec2bd8f4903aa159c0d082a503260cb47c88a87146a4e2c4a089ff04ae12342318ef121961e242cf8dce865b3d241528193032e068453d81d50ace0cb44b0855112a619f401a938b1282253c12b848d157e1fa432f432d8afa00a450c83a314524e2c23289f10fde0cb21d1c56708c22afc196c67d0fb6091c31742a5834229ec2be8f4903aa159c1528029274e0cb45248f55157e1cda196c0290afa159c22183a3271615f41964443888627c42468e2e888700a42b383a3957e00042b485670e6e1f043f481591e963ca2152d3a714f615f41528a08865b28a4232935c854b068453d857d0af63d2423082a527160cb49ae85ae865b124451b42a583423d241528a0112ee2582152c46114f615f47a481d50ace43244a7848d088618ac3c485af0f4a1f8401a894104ae3ca20d0c1a114d507063cd8d3506c6065c3f890c883433d240ea8a7b054a068454180010ad2116c2b381c10316065c0c9832d0746095c4a08a068747129424d84810af614442af84f909e20e8a288d03712a2121e2b3802906ea0d34217805b190a370a196c51114f507067a48a7b054a068454180010ad2116c240857d0af6070427984f1065a0e8c7c88a3d14960bdc2e2922887470bcc5068a1b0b8a48a450b432d83aa40dc2b382571282281c12c8d4b140627d42e282e083832a0c0e0832d1466075481b825913f90cb60e081d5054a129424d855f1e9229ec0d08a83000215a422d8481206e15ec1968f9113fe28d4776939d1e461d0c39d824103a21cb469a879b0e0208f41668efd04e63b3c642827d07460c1c1de869e87473e441a9836300b6477a196ce0724ca1f7a0e0c1d5054a129424d855f1e9229ec0d08a83000215a422d856712820cb485b8401085a4e9c0e087df1a6a1e8c2bd80010ad21414771823d1dfa3cf2196c1d51e9229ec541857b1fee0d4c50b867d038240d42d242e185e616fc3dc8d35058b1bf40ac81750482095c38041a19e92165c53d857b03aa0a9424d84a5206e15f4000856908be3f3424382c514922a1c17987d71f5a14944848247034228dc0c98f551b720cb469a915d14ca0e8c2df41a18af62a1c123857d1492159c4a0826303420d4c7c987590316074486185ec834300a42b3834d0342479c3aa41a1805215a42b381a10a5a3f2c93642c583aa121c152903708be120453d857d1e924e9c16289f1241217dc51442c5890240dc32e802908be15f42bd8153000215a43eb8fad0a4a0b14361870104ae0b82361c57b0b2e054c2b38241055a391412a87dd05da1ce48628f2f02b50b861708e068cbb117c0e082e185c21f7a31cc5c50f71121e22f82a50902075481b8a7b0afa15ec7a48487032612443158f9113fe257c6e48eec8c573d249048d4b0c72253a243c45f03aa40dc53d857d1e92121c5248a0115c62582243c1d5206e117c53d857b1e92121c7a48a7b0afa07542d785f783821f7c3d185d68b5f18ac51442a583aa40dc53d857d0af63d242cb80010ad2478480180350052117c9a885af0bee0a9451a8a29146e18ae7f28952854b07540148a7b0afa15ec7a482a5092329245438961091f0d8c6c4848e854b3d242cb815303aa00d401481bd005e29ec2bd82a5090f3e444ff8ae312bd0a967a4819305ee29ec2be867d12620a944f889e71dda14d43a142a58cfa064c31c894f04b23bb424884870e861cec3a08d130e5a1f9c3d8830b054a19722fbca3d14c62564516863914c916be000856908ba400c28d857d0af613dc2d7855f08021c8a2d7c00123c200bc810900308be00a401a903702a615a48e982c50b5e27fc500935d13dd16be2cb8153037a120c0c98533059a09cc1768257040214267c58dc0890728a45718952858b00042b4823d047e453c13d82e304a90aee27b84f1257e400a102c26d090507560a981d506ba081436182c51e360aec23085090ae64e54377848b20a20fe472184cb234a2972284cf1b0576118418182f9271618840b8858713f63c4c58887890f22257468c8005186627a41358a5f25c249dc8d242bba72e15cc2be8a40840b0d740ea82bb0bee1424102938b1a96122c2d7826b14fe15f452445af800215a4931823b004e09042a892991c3a3922284c5f706ba07549d0850914da4e2c55d89fe8a1317dc17a82bb06ba075400085690b5e29bc13592630476009c120895b253234d439c85090b7d)) (q (ReplayFast.packedGroup 6 0xaac23c844b253d253e2be87e9066a3a2c18f892b080a0d046e987f505e2250c225857092870bdc17c8a5b137a02f457b49318956206a155c6210b8e0bc41558635104d24ae2be87e9066a0c7c2a287f500da24962af846d115f0bdc17c8bce8feb474494d8fd922691fa617c82f517820bcc17a8787175a01b41eb87e90c5a0ed42a287ef9582157a3f4c3d70afa1f7c22490068fbf459c18f47dd85ea328a3e9c67d1dd11e261f0837f003237a23c3c2f505ee328a395c8450d42211a07ec0fd0e56197a3b0c07f1c7a17b22f2c06f100d177e15c83271006002412a861f233209ec77e823e80db171c17b82f305f20bd42ae84c509ae136426a84db0ec215f49448e8b1b8a0c7c00c83d70f0e29344dc8c9d093e12745ac8ca7022e20f441b87890c2219142ef85e51c7a2104418882b041201b441791cb100d1e2642182f705ea0be464e8ca50cfa188c3138c9f108a20d42ef82b90b7a3d4c12a478785f21d8426b84d50afa0c7c1eb82f70936332a3b0c2f305f21d6424d8c7e8eb30bd41798c648eaf333c2528ca68e9f431c28e83ba8dd700cc20492ad079e1bac1a5473d88be090407580e90c9619347e08e3d120d1c8e7218e4d1d991c86246824708ca3e6473746eb8946157a361c2fb1c091a8e0f087e48d3f11c45a6465d9ef212b42b68d9c8c871dd497643778b1644c41bb834e8a5b122c696428d933e0a34296819718710ab611f82ad047518be6ba862d89ee4c3a315cd871ae917de1ed83d10abd16be0ca8ed28b2f0bcc7e983068aa3119c94b452d83220a32288d31905dd0dde1bb855e8a130f5c84e9135064e36449a1847889233f441409303069d123e6c592050645121e8b88d8d04922ada241c96b1c9a42ea1f8c0df26210c3e0718fe6854b187c17e89410ae109de13b825f22ed09de0008569047a08fc13d90e6840b471c4a18ad883570be417b8c6c830b00042b48185081e03cc967845a830b00042b4904281e7483426e855e813f15243b4404b80963f52026c0f30126171c000856b009a061404f8d2103f207fc799801905de434c2c38287050618cc1bd9248813f0134000818501e6027c0d591c5049e092c177820f0422190c2c080290ad209dc1028b1323c247b4252845b090e016c2af835309e228341d1830e840b0134079809f030a06ac2ba820484ef01340c280f3013e06ac2ba9037040b28cc04985c114d60be47db87b11a6a344c5028277142106ae0008569035608fc156829704020bb412a41ab85aa09ec8ed8200830b00a47bb404d805200042b58d6f01e6061404985c7005209042b381ab040a0bb40e581d10e92085c152804d20fe02d450683a380c62792152c0f3030a024c2e381ab040a0bb40e5821704aa190c31080290e921d3c2b383a3069a41fc1a983f1061e0a921d1c0f3030a024c2e381ab040a0bb40e580290e9207441208567009b01341a7805909b604a481b83a314d5013607981850126171c0d5820505da00040e582550c8615d42b580290026073c11181d1013e090402683352006043c1d18a2313ee29bc517939d14cd0e8e04985c11f6e34d40ad8a24861f024c000856908b613ac5068e2714110a9604985c10ace0a941a8848114d615943c78f2714190a961a980930b820fe45358fb7254234ac4d88a3c830b0a440c24205a1a600a41778c8505061e7c02c837b0b0d06ae17182e7052e07cc0e44185856a0722064c2ef22320322079c0930b8e03cc1528205035606149a38a17000215a411e823b0396409c8ae84f10b064e7c7e3846b24aa016c2af891322cd06161028185061e16142c18a46830b03cc0c282a5040a0e8c50b80010ad208ec12b80930aea160c9cf845f0fea1d4c68981751422064c50243a3800215a411d825714c615d42c18a5d0a122882102c2a5000215a411e828f01260e8c179839f09d6457422d845f24f21cb43fa8a0c80b30164102805a835700042b4823d052208ec166825d05de06ac1529037030a024c2e0830f142e15d49cf845f090615d450280930b821a0c53a448394a2287c221c19305c106ae00b81d70355032601180c91ed90c3e00085690476095c07981850886024c2e0848324e60c3a241cf47000215a411d82570b02142450e444385e63d1c0e581d11b8237f21f8c2f705e6298c2c08a3c87473c8404986bd0d3a00042b4823d0522171c15291d701e617040e581d1048e366c4579274854b061400085690476095c1528a090aee283c04985c105f21ec46898f211a762842187cf471a76289a152c0010ad208f414782a5141e285c04985c11f6e34ac179839f08c213ac276900914190a9600085690476095c0c285830aea0bcc04985c1140a4dcc50842059c06072a079c0f3030b027c51940f3800215a411d80f303ea095c6888d1314aa024c2e082f50f6103ce000856b0052004c00c81f504ae34446898a090126170417987b0813f159c013926304c603cc0c28d61000215a4148809e81e7009c931826304b600042b480f3047a07560fb81a185220bba079c02724c6096c131822321d5024e04993a281db15ac2b385691e6202aa05fc03525f502ae502809394f62a0453d857d141207547a4859714f615ec0d0820515a60ca41878093054a27dc82f84ab0052400c4a7845f091d024e0ea8f4914f60684187857d0af60e8c0c9809307e2) (q (ReplayFast.packedGroup 6 0xf4414460b86de395a2f2c60b210a08743aa44f58002004a03fc2f905ee13d403f8cca89e713cc47988c30b3a221a279c4f310f6166444144f38b3e166c460407f8bca12ac30d807f0ab613cc33685290a4a3ab40008e8f0c4919b635b881b0d61189627a80c08b5f16bc04c88250c46209a2d7c86f0c4621c2149c36b1b160c7c003862480ff179424d84a50abe12ac30d84f500fe01b437d82930cda206c7fa429380da01fc30d85e5094a12ac37d84f505261acc0609281089201fc2f284ad093612942af8e9b090201b427a84ab217e0dac94e85af22fa0bdc5eb8bd105ee18a433e8bd88eaf0dac0148e67224a159c312c4291cc916be17b82ed05d218140f987610c4a0a1413d828310aa1e7c2d78b6119b21d5c6228259111516be17b87690eee30a46038b3f0b5e266a3bbc77703a6337c623920916c51dde4fa8a65241228b23b4c895112e166c43a476185ee3382312c2f70c4a18a43ab867d19be30a40e98a648eaf334c61081d314b918a647188ad0c5223e2149c06d00fe0a4a27ac5e500fe01b427a86b50c36129425584fd0df73aa440d8e888dd70be467c8cf70cfa33b2112d29b005e0eec20488dd218e0894687853d1ec2159c3758e670a411ad617c8bde894312c4250467f8b160dbc2bb8b5c89eb0be417984f50c361ad227ac5e509ea19fc35882f90d6e24c417986b5a43e0f5463f467f89ea14a41dc45e58bca145c30d867f09e61e1c35885291f6119fe28b861b0bca01fc0368ea90a2e13f43c34669864e40cc6c5466386fe157a2f2c5e50a2d18d600480011b15179631a85470cc6002400080e1089a130426b8d8b21b2179476a46639fce1e1a31ac6690f0e3b0400082f905ea3f9c657460186de48e22f2c6690a8e3b9203fd1f500fd177e8a381ce8a6338a47c1923880ff01fc28bc2f505f232ba0d5c2f305ea0be462f858100da32b42b084d709b2135418f8645266637141de86bb04824b8c60c407f8c1e0bcc03f855d09ae136426a85170356160477f86450d920c7a28bc07f05e60be428b8eff18fd145e17982f90a2e0d046e68c7e8a2f135426c84d70c1e01b428b85811b8a191418f8d75056e073c7f481cc8a432b2406e8ef905ce3b9a28bc55d0ab201b41fb83b680ff01fc2a2853d09df0bdc17c8d75199501fe17982f900fe22bc269c13318fd133e2c58e6c82670f549ac407f80fe0bcc0d585811ba6183c6e6928123060cec2c78341068e346c18f8f0b06460024099407f876e44e41dc406d80da1fa406a807f094a17dc21ec3b707721004316407f80fe10ee17993248833162c2b982f10ae10f862c592a4879349548ea812885570bcc0d582f704ae096461a8f1f23b2187c0718f531e55035603f80c185ee0bcc639407f8fd201b403f83e107ca157c25280c080ff1fa43fa857d00da374c03f831f06de0dac06a84ad094a12ac2af82090c221b343e34209863e40e435a8327003a0d4c40182f70236081c10482f7032e335c5b08247022e20f442188350c46177c422420785ee271c4e289bf0cfa238c42180e710b214848cc411b85ee046c4cd89c7138a081c4df411b85ee046c104cc2718422cfc61481f18cfa045c421411b85ee046c0f88b6716c2081e3e98f5483e30bdc08b9047107220bc38391cb0e62201c0ab8f5500e2298a08dc2f705ea4b6c67389d3208d03563f480c18fea22ba03fc57d0fd2374c3fa806d05ee0bc417c807f06460cec1b58fd9267226f406084750a8e12cc6ec8b5f241e334408b883f108e1a8431a88448183030403387e90afa01fc191836b1fb20dbc19d82ab0fea0bdc17882f90902333406a811b0cc642fa08dc2f705f20dbc663857d1ba626f4033835308be0bcc47788d7119a143429884190f9a1de437d81f1183e065c2d287c10236134a06ac7e90afa01fc191836f05ee0be43fa8cc71ba626f41b58fd9055601b4179867f0cfa333c25b84b116be157c285920f022e20ec41c883f08322512060c7e90afa01fc191836b1fb20dbc19d82ab1ba61fd403685c705ee0bc417c80c1243203542af850b08da149c52d89bd198e3334103867d199e12dc9168b5f241e36ec08b91371056179441c420785ee0bcc17c88ef11ae23342988419079213bc3bb40d58fd2129445740c18fd215f403f832306d60dbc19d833d06a60aac6e987f500da0bdc17c82f50ac224942588757094a314452d8c1f137a331c66681970cfa169446688850f86472c39c92d7104901fe22f82ab0afa1fa46e987f500da171c17b80070012007418a801f1d620d347fb856d0b1e06f409984ad094a11b422484712256157c34a807f0182081c104843d03ea2f4406a880d102a167c41240d59d4e085c06a80b90ed2073a104c2f305ea2024425882b10a210ec267820910ad10f617b8bd117162e7c0c98f5100e621f2103ca2114ba28b4532935d14c5030603687e91d620d342c78695094a157c2b684ad22563fdc0de80bb087a18045648feb0a2e0bdc0608a6100de22dc41c803d131101fe03f931c81830bd4425885110b221244278207012e030228bc20105aa0b3c6944133837a0bdc17c8a5b183e331c621819310fa21ec9a888870b32220c7df880d128601c409980b4855715f43f483351bd23a2c18f892b085a1d8421784170ab60d042e382f705e6253c40b88090a2e0f243bf87ff00da) (ReplayFast.packedGroup 6 0x12b45df405d8556020445782f1003203440338d5d00b9019e00c84d709aa38aa02ec08105560344457805d08da4ce42af84a700cd017602e88af084a1e1a068c01900460dfc065805480cf0bdc17a805d149a006403681a909820f8c60b8de7100501760408023055622bc71c806701a2030c26b83250982151402e42ab915e136c14480c1055604b403380d124260c9625480e106761f32155c28909b604b44579213095e0bdc17a80c105562934036801907c601442868e5f0fa50aae256921281030204060411b85ee0bd43af4081915e020424d84ad02364ce490982ab0f9210d42178eb285570204457849b02364ce41b584ad242601b403f847108da1b3c225836705560bdc97483250e661ddc3bd8627022e4a0485f85af108619f467486bd19bd1dee422803d11891dde940875785ee01fc4e4806d13821af44e390bf0f8626fa399c2f7104e201c313811713921af44e0462796c61af45b5432585ee2bfc4e28a630c1602f4403411b915e0c9408d90332331105e35e841682370d9c040832506de22bc252849b06d6157c2f29039055610941a984ad0316200c909811a8bcb160430887c70a52147c714432586ce020445782ab084a4ba419285e5063e001c252862707ea398a313c367010222bc155842525d20c942f2831f1b8a12940de83f51fed179645784ad2426001c31a8dc500fe01b42b385690b0215dc18e834d08b642fc0de92350b6610b42f245b385ee139c2d785b3108620dc2cc88408b670bdc30585b31186209446688f3007a173c4e045b38c4616ca305cb67022e27122d9c8e10b3222ea2d7ccdb19a61af466b44e785ee211447c8827118a23d401e8599137d0c9631a8dc5084a36146c58321037a15a47d68ff708520c92212c01906e21d5c733863506420c942b48fac81030d9c15588af031601b417b82f5194e109404080191cbe327c273850d194a1f4c85f867d06a60144471884301d21efa286c5810c223a4c7b98d8b1bce038474644e785ee0bd40368ca100fe32a435d86bd194a160430887c68103109417b82f505562934574806d194201fc6548367115e26e497480bd103a139c41386bd194a1604308864d0c8a1e9c7e085b3100e362c18f80e701022022273c81d00fe01b46fb880901d6039c409880705063bca212c2f705ea0aac5268ae900da328403f8ca906ce22bc238846d194a1b3c35e83e313724ba420bc0bd104d0f8e17b82f500da328403f8ca9115e11c465286bd08da1b3c20b87d30aee0f8a20bc2f705ea3294653838520721fd21f1c01905ee0bd40368ca100fe32a44578471194a1af42b087d3064606cc1de8c1703a60f2e1238af486cf22bc17b82f509562efa155c8af00fe01b417b82f305ea0aac25584a7095e127496c8ca918ba3284574833b194a1af403381190796156c36783668797157c38287ff0aee0e4a1b3c8e5253a0df495e8c151b06236441385af0136139c454411985ea0bdc4dc8ca11952329435e82f318ba11b490786cf0eed019e17b82f500da22bc2558ca100fe32a4253849d05e6317419d8ca50d7a4b64257806700721094224846d0abe1b3c909841707c60dfc4788845119e231408c850d06ce1dec1e5442585ee0bd46508ca905e6317419d8ca50d7a185c0c585611cbe489c30585670002161422d8c1709d648d447288f90c4e056439987f70d4a1b643388257186e109461f460b803a1c143318d8a867700742c084711d261c144888d8a855722bc17b82f505560cec00a860b0182034460b81a90952127c070850f0f9b0bd417b8ca700da328403f8ca9194a1af43f4855f08da1ffc3e68e5f2072147c3fac7c3193d1fa61f1837f1b321f4a3e6c46d1ca61c120d4c2f505ee329c0368ca100fe32a44578b590352135c1c284c1193e154c29e876920721f323b4c471233106a645781a90b023a620d4c2f505ee329c457818b0fa632940d48c3f04b2091c61b40d1893612b425283710ffe157c06892130f91182e17b82f3175e0aac19d81b3115e0bdc17a860b06e22efa305cdc51e1613542388449089a112c1f1933b0fa50cee45782f705e60bc417a89b91356126c25287f50ffe0cec2af83e31e150cee252860b037a00d43ff833a855722bc17880390ed21fa424d84a5055603043ff855f07c63c2c0de803506751ffe00e846d27190cee00e849b094a157c6ee929c855722bc3b487e9095a062c17b82f309020d4c19e833b0fea31dc1558b4a8feb0cf4252849b05e200741b5855f09ea1c123f4c039115e01fc03682f705e60bd46548c5d1942329c64f801d0efe135c1c9855b07c63a4c85f87cd994a1b3c3e6477f85ea0bdc64f82f318ba22bc178877f01c21f4c82780128fa70bd417b8c9f194e01b465082f318ba01fc65490bf194a1af433e88f9246a1b3c29285291dc11f3635e87c38cfa23e23bfc2f705ea2d6465382f318ba01fc65488af2426045c3bf84c10aba136472a88430b0219f4652477f80fe01b42a9853d0a8e48e441f88470d9e1a844224769915e01fc03682f705e60bd43b48ca918ba328400e85770e0a1dfc72b8d850952484c238877916b11dfe17982f505ee3174887806d194201fc654803906fa157c29e84a916b24664238920f0ef31b3c65286bd0eef045c422470588da38ea155c2ab15ce1c148234769915e129430580c08c4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c5af82590c0613cc78788b51162167443c411185ee0be417a8c9d2472129c3e940fd81ce148c26a855f0a8e0c6418d93011fb20ef4037807f00da120408893391fee4bfc2c590ff094212cc8fd85f10c0e19ec6ba82f705f215846688cc9188626f46678b5f04b203f432f836906ce1f8c35083ec82230bdc17a80fb07b22efa07dc0e70a460c6418d93011fb201b46ba83f281cf0ef403f806d05ee0be417a8dc50c6a058407380fb1b0a001c00e8f891cc6448c526852b0a52327460b8ca91942074c1e5814f0d7a329207dc0e702c218d403680fb0222448c6f388af08b615b42b4834d026f001c72a411182c203ec7fb80e70c6a371403f82f705f2120400e83e71b1612842b385690b020d347b880290222116c60f8cc71886333c6668b5f13463b4a088c53d09fe126c6c340fb81ce18d417b82f905ea327407d801d1b1615a42c0845b0fa612746c340fb85ee0bd417c8c9d00da0fcc8918fad029e185c3e940e782c237141de806f00fe01b41ec83d502220a8c0d58d750c5a465426c831d1b1604dc2c080fb01cd0c7608881611aea18b426c86350a7a4bcc8ca845107b20f540d582a31b8a0ef4037807f00da0c7409b80e71f861f1c07d40e785ea039c0e5908509e6306c52881d31969039e449883101ce21320d5c1ab0c5a090a0d5c06f00da13642de8f091dae072a088c3d902c237141de806f00fe01b417c82f50ac20d0c2bb8d85000e398c6598cad1832293c0e9862b09b204447a7856d03562bd435e8cb08687058431584d900de01b417c86030a1905866e2806f00da0be417a854502c20ffc09984d9089630641a083430cfe18c42798c2c8897151409984d908960f641de806f00da0be422984bd06820d0c318850d89e633b225ec2f905ea15845278cab03a613cc2f88d770b9622342cf889688a7136403782f905ea04441a08cae889701bc03682f905ea32b41a083430cfe18c42798cea87ff058445743cb8ac2216c47280eb15e905860b0851d23310d1e17b8c2b167e266c6138117108a1af461141618a8a01b42af849b093a05847c491f91b1616043e940fb85ea15840e88d7709e632e465a8cb718361af41e5406f80ba01bc1a380fb02c30ecc8ae40fb81f601bc1a3854502c2109402e83ff09ae37943168ac0884b135499b43ff81f63c2c18f91250aee06f407d8161068e151402e806f0546267420a4161868e03ec037842b02c20d1c214805d00de11241dc434781f60d1c26a806f09ae058631a816087c70b9c107901a868f03ec02e8347079e18aa1bfccc319761af465f4369904200f445f43678c4a231a1a3c3b700b90cee2e788948547126c25281330276129424d813308020cd499c862d1dc104ee94d862d076901be07d805d00da145c840929b16520cec03783b71aea1e146c38fd90d0e399c0de406f867601b402e851701f64a6c594806f0a8a0a8c25e868702750a8e19a8343253612847eb920d063d04ee07d851700ba0bc410a929b06760cd49808019210206f4811820f03860a0c14582e900de01fc2a29099081237cc03684bd0ab2131426a86d502760c7c32486eb10b2172446188fb11f223bc3148825115a0a8c1ff433b8a2e03ec02e90810ace00042bb833b0686382400c81bd204605e44a0433ba0fe1e1401481bc842b24f400e801306863d820ddc54b07b200747b083b91bca4dfc190406f8a2e01bc02e80fb094612cc2048133076d01be28b80fb00ba00cc15582f914d60174036807f01f6128c2598133006606ec03782150032374c0008e08842b0be467992e9064a205c2e985cf101e209c10a9187057a200c0f9406f85f201bc9748823064b2c2405e89ce80df232c00c83711d6644946f983690a4e01bc41142ab927a08ae00e8e08837708742d88e791d62181207dc0fb0eb20bcc17c8c7f095a2d420b0c61f02c106e6071816181a24bd20afc55f241a4bca037c06f10ad04f673c8e7b076d03ee17982f918fe1d64252849b01e20174178843d01a2073c0e6820f027a11442e490e3076605842b383470b1603ec564815f1b9606ea0b0c20f20fe23742b880290402058417281b8827b457402e40fb88a2114c94140d19ea60a4414b822a81030bd46324067a03a0bba02ec0c1055622bc03f806d05ee0bd402e80670ab2157426b84d5093e126c4dc8b5901023e24964836681030bd402e82f7115e019c24d89b9093a135426b892d0efd019e02e8081115e01b4068855b08da1e1c255813d00ce18d46e2831f16523eb43088d4101f5019e02e80d10ab622bc09e870501021e1c017855300ce0cd4290413d81021e1c02e85770b0a03ee3f981bc81a303ec04082f700ce0bd4457805d01a20c945ac89b900da328403f8ca905561de400e85810cd21da207dc2f700ce0bd4457808100ba03441928b59137201b465082ab031601fc2408a4d266a305c87e87310e0e1c9c19d855f06ce413c2c08117208e010c07d8353017604f418f842901650d9e17b82f519421de4654433b8a7a4662192c4a5005e04c42af8e631cca0dac2c98dc503790346033805d05560204457818b00fe01b417b848108e21b3c06884ab267204c41b58ff7005e398c0de92271e163b6c21a84e70b5e04643b081a983521af46748ed3189906a666f8ed3188d04663138b6681a30bdc17a811916b1019e45782f705ea) (ReplayFast.packedGroup 6 0x10606b80d50082039c21880fa81cf020406a804109561294037807f05ee039c2ad84330a0a43fc91c82d9a17e0b262798cd4854f0bdc0f882a70cfa0b62153c2a711d507c608b89be81832da45b0867d16cd0106020842901020304051d2cb037d010604080c101aa0b2417b905b1ae20c341a5820b26d60d24228843b000e00342b3856d08d24d5422e812724b207c4051860b16ca0bdc02082d9822e271a020c04110d621bc18d865310e60b646fc404185ee03d44c48b9f17a222f40208ed28147030441d882d0896028c4038427106507c6060808105ee25a457c8b01152207c457f430d81aa0c34801431b81ee03d443042c9895a038401982c91b3e0d2c2b6830d08b10b2607084ad08520a7c18687ab08ad0a7e019834f0ada4b2c7bc40d585ee0bcc0408c728183020406a80c084f3148c95f40d581aa10a407d829f01020b2418680d7081a0db41b88df5026209e422b84550a52038430b81270dc60c6617b8b6513860c6467242c981aa10a407d829f01020bdc17a82c90a4611a40988ca2859310a431a845708b214fc85b856d081e00bc3a642a781ea21ba06ac0d5053f0204457427989f24a120dcc56d029e1a6417482872141053e2b69333082e191208dc4f3029d044608b882e81ab020406082f10222035408d41118222035c2ab935b005e12b4564414f8b5e139a088c43501c6187c7d6811101aa0bc408dcdb7005e035a088c43501020bdc17982f507de317403c8dfe81ab038c30f8fad01023e2418d80d52005035e17b87dd0103035c1ff8111037e13dc040811b05e60bd4801891301322eb205ac0b5016e00ac08ed1010291034630f81b8813300bc1a5408187fe04440df84f72006244c071861f0102046c06b82f305ea026456e834926d6162c9a881cf01a2072c570901909e5026604c811101ae0ffc81081bf09ee400c48980e30c3e0be417a811d11a6219445c85370592025c2648819086a3af4316889123a6137c101883b11ae03d413c84970f32389414f82a70f02214a08ec0990222035c1ff9021037e13dc801891301c6187c7d68c9902360bcc17a8473014610d443588630c5a137c235886f023a21b41c8874708763c5c6358c6718c61b3c0a7411d8836132417b82f305ea1664195845306c9026608880d707fe40840df84f72006244c071861f0102046c17982f905ea227c450885f113614dc264841b092a026440884350c5a474c26f8833114e03d413c84970f321e5c381864f023a0d9401c85990722229224ac2f315c911ce051809b101505ee30f80e325e9020608d82f302f60202225c82d013220ea213c435249505ee06b811107fe046c17984270aba10c4219834906964dac2c5802f02f6372c34c8472884f0ffc08880d7084e112c4b9802f0b160d2c6bc900288970ffc08880d705e6046c225834906964dac2b6858b1b9600340bd8fa923ba11ce2798c868897035c08883ff1aea13dc4899002884f0ffc06b844b0862109c17982f502363192054c0a91e09114e3b3878288970bcc17a811b0222035c632843b80520d2a213c3790c5d0ffe08d843a82f7083c0bd43ed89ba11da08dc0d7079e046c6ba86b5064b11a431641338776150c77d8d2e82370ffc08880d708a20dc409985550a5e0f3c1eb82f91ae2180c1ec8d75089615042a184fb0f3a3f548778453064a11cc328858f1aaa183408d8b07161a1af4585411b89420fb440e88191046144c263841d02350fb617c82f507da235446884270a26131c24a447385f211cc584432585f2209c1928a6a88e7128423988d107da2072239c4a10a26131c23943ed813221a44368513098e0fb2250c81f11a602644354473894211cc46a44a189420fb441144a1813221b4239c2f919f20fb446986590ca622cc78788d687db10741f6445391fa239c47688db11ee20a42638513084e046a228c3490696159c7b54133826640ac1a4834b0ace001c889444b89ee40ac1a486352561105e15c86d487ff035c0888517079e0aec6ba43ed8a72046a077c71f01dd0c6608b8318876711c4308845481af035c1a1c2f5178d0c762c786171bc62c0a18cc72b107d035e1d980d7022206fa06bc40705f20bcc08880d71ebe40ac63f40d7880e0be417984d305f20bcc63f855906321a742048407085204441ec83d720560c741a180d70796371423986cf06cf0be467989cf19ee29ac20b8b0886870da431a84e10f3e37cc3e4431d9cb219fc0038d528633102420383b30852044418e83d9205604cc7af834306ce0c646e28369079636141f3c0071cb10f2e17c838b19d9029605e819101490e2e0de80d706890da601480191bd50d1617c89cf189e29ac58480bd032a203218cc11107660c74203902b02660d0c17c8cfb063a0d9c18d8deb068a0c6475f436782220ecc18e8407205604cc1a183d507ae003431a8fd7069e11cc2b683671d521b9c17182d30a750d9e17c8cfa868711a431a8456863b0ecc08881bf087506ae218838a822304440b0c2f3176d053e35e887082230f3c1ea80e71bca46b207dc0e720663dec07380fb05ea0bdc186903305f2466464e40fb81ce0c34819919901f503f617b88811112221c41786230c1503ee0738335206613ba073c06f00da0bdc17c80e709aa0c647ec831b0a46157c98080fd01f60f6408893391fee12842598cc71886)) (q (ReplayFast.packedGroup 6 0x39c8638fb100820ee407a81b90256039c020843d071611ac77e81cc837304ac02080e7077210f40e7846b1df903d601e833b01ce0be4020809b025622a40dc8401080e0bcc450889d0a2a06fc81084f10c5a217c18e80f3098a137c27085370dc6226c453883301ea22aa179c03d05e612ac22486e3114622ac3508bbc867701041db80e7067604ac02083b90716113c2f684191ff90cee0dc919707de0e2c19d43ef81ce010404d82f3191904ae02083b70256039c200862d0936400a1e5c61725e613dc22d436d803a0222159c2b3230903d632980f5083e126217ac42d1f89039e0738041076e0ee41b6806d05ea1d6409d842d05750ed62b98ffc86db0db417ac04105e60bd41db83b909e231941c8c58108e238cc6f2831e86db01041dc83b706da10b43169197039635dc1c8857707020c9418f436d81ce453417a836d178a0cee020833b076a17442ea88ca876b010446785d311e90db6073914d05ea2f14020803d02f607141b6439181ce453401e82f305ea31ac6318c670d7a22a41c5c1c502f50db644e88a90b9e229209dc57d1a7a44d409d85ea8487090c1928089085e0eda121c46908da090c0df418586420c9c2158184856b0ad412a82ed03e5021620180848677010444c833b111d0d9e1dc82b7039d0d9649c85fa868b17ac2f3813b857a45b2088c2f7188a30844df8b610322044202bc0d50032374c75983710052015c9458569000210bc09d83208137035404d433d8b163ea219bd11f1f8a1812195c32507710c6e00091e0807b00f40b0431781c2358a186c4dd09ae400a16cc5530aaa11e201ec03d068503ee00480010645039e0208fb081af13c456083b480bb07846dd403d80820bdc17c805d01ce01c401e8cca80e30db46e98029224a159c868403d8082039c1b68f0b0aba07d406b805d01f601c401e8f5f218e06f427984df064200741e540e780ba01c406b80e705b20c3418d856900020c5c4578d550672382218dc05d05ee0be466581f52046017407380d700e20b64186897306d601040a680fb1a72455c1c5430d80820bdc17c8337076e332a16cc041029a03ec17b82f91e163d7c0de84f305b20c7c1918007069e0d2c2c78ccb0d2a101c200847485b315a400085810e321a6c140823a829b374c2b38f3881cf035c02e80fb00e2010403780e71ba60dc43cf85811f6a13ca073c1f500ba01c417b82f901ce332c095c041077100f6037875500fe01b406b80fb09e604ac7e0803c8257010417b82f91992310c4de8195110621f42e785d3111221d48c382bd063e160436840e780de035c07d82f705f2053425b80e709e604ac665803d80823c2c037875500da035c07d82f105f2085462789cf032a21ec417803d1f8e2032073c14d096e14f4037875501ae03ec020836b067a0cd40738fd90abe200c71d85210715053606b80fb05ee0be40a68335199606e602083b6829b14f4037807f008213cc85f8581063e11d428d929b09fd03ee17c8cec81cf000417883170025017606b804105ee035404d805d06d60dc40738569000215f42c28581062640dc22c845b1d5a01bc25284ab246a157c34a814d19a9039e02e837106d60d4c02080d50136035c17b80e71c6608240dc880308da157c10381bf1eca35ac227928d19aa338467189c3189203ec5b242c98b1e185c84d866f001a365a0dcc0d700ba0dac1b880e7037206f410fc1bf0b2602fc80141b9808207d406b805d06d60dc4073820901aa026c17b81b919a90826719836b01aa40e434d858f227e185c14083270cf211b46cb8d6b043d06e63aa804101ae0dac1b880e71c66035404d82f7037211b42af82090b1e185c33785411b2e087e006909a8413117c6128ce119c64d74624420781c200cc948854d0a8619720dcc0d701ce400a0a6c127068e03f40cb820681cf010406a809b094a12ac25684250abe025e2f2820880bb010406a809b00e2035c17b8f0b012e374c18f832308e244fc34a82c900ba3d7c0de409780823c2c06a809b00e2035c17b85670ad200042c0903701ce001c0178029006a0c840de813b012e0d249b582d8812f10bc04b413ba6724dd4397834881cf16042b3804101aa026c06b82f7069e417c03782d881ab11a41b68635063e0c840038b1281374a6c09d862d080e1fba038c0d70082039c03882a31c664a6c3018f9f0c123adc2be91d10bde0bac81f846d0da501c607381f50136035c02082f701aa4d6c3018f9f0c1215f410e821f03d6374c3aa8c25181221d443e880d00e2298400e8b1c8137039c0fa80d7008203540dc8033005200d41c880971e1630146c9409785ee33544e18c49032a2bf40de880d012e026c42e887f0a9a44040a640d585ee035c66a8041090201b403f806f093612ac2568fed0c061d5406a8ce316ca3c2c6248ce1241230920dcc2f719aa01047198ce10372159c2b685930b1e374c73f8c4919c6270c22f8469032a19f434a935d110e30942d88f0a83730d4489880a282274a4c08940fb84b248aa073c2f705f2332c02090c703ea01041db80d705f233b4856911f25de456410e821f0eaa0d1206bc04105f215dc6cc836f0b160c7c1918007003a398c72c90d10a8a01b403f806f21fe3efc2169339239211d4457840906ce33ea040c585212d010604082f705f2010466540d58ab6160423881b90525) (ReplayFast.packedGroup 6 0x15c44a683530a2a0094957924704aa12a408f912f00b202a402d4515931e144e63a899289ff2f545c280030aca1ee439c8bd50e020904926815b03a214d45ea80e30c3e128413f830109fe131a286c01502c113fe00187b11a2613ce7b48e5a898f2a2c4f6910912e913160018bd5171a2e642e285bf0aca34ac3b984c5171213bc5c883bf0f1a2e4418080e30c3e131c50280611c1d13160018bd5173213bc5c88065098a17142b287730b7e34ac31c86fd04fe34a430f82ad164e027c8eb8e5b03ea13cc54f84f980c6383a279c065077e00bc05c83f90e5e02949058c0b1f5a252a277c30109cf15cc70544d580061bda269cd3b17dd0ac612c82b11665132e59e8e8717dd13260178e2c898f2e245c88a9f077e44248268980898b096413f8b26889713ac22544bd84ae187414e823d096709049a944b1889e1254227856908f112861e086f31dde3dfa24ac9290929126655289872212282a24bcd3b17cd125630e847288f30004239c29d1ace08f222bc45f09d64662153c02f054e0d3a1d4c46307430e842658b6f07524032229c359129a2d02228cc111d3d113e21e801124dd112e24081be8893064c1b542b185621c0221ed26f0002353a219c19106d509c6084907b021d04de2c886710cea45ac91e827103124d7c25d8136884f0064212c4890e45107e2c082fb1b69106e00187b90b7e01fc39c879b08be2b0c0ac44198242123a20bc00303221ee41b5873904ae4a64120921c881b163c004800d069e4ad42588e5487ff15dc2c4927e858f056439887351a6a34643d287e10f6e0b1a1f7c48906be411472443b580060ed21f3c465048e3d547178c370e6a195c77b43b586d61ee412b8739152a43b21c5d0e7039d0e0e8bb82970b410dae0018d3e86a3000c1e39294868f000c0c887b10b7e344c69a81750e4a49321a1c5791ba90ade30f858304a23b0c751930523220ada19fc1bf26ce34a219dd369037d0c668fa8f0c862f3b7c8908158862b0c048278db68627187c72742f980064b7a0dac1b505dd0bde0018d3705c21f9c0c58d010cbd0bce82783b31c661d3485b8350852712ac252849b0b0211c42f282930abd0bc60f083ea854f02941a6413182620d2a13fc0e30c3e12b4019930b1ef1082630f936083e3498478641b98e02409475141a98aea46aa0b0c2fd00ca3cb20a3c2ff1bad046e00189ca82330d6473e41118006170c69b41058706198a07ec01905f636da079c61b07ee0fcc23884691f1a3aa2073c4ad01c2115a059c0b31592041400940558bc6015206ac53d26610306001863e814b126c09840a3885603ca04bc35300ff000c7a2406f828e042a036c61708b6401c84d40578df2000e00181608083474c093403d8cde2a9c33c400386861ad4073804101aa01bc02b800325fa12ac89f8eaf1c6600f41b5936b01f60c84052869b0c7a0a0490e403d8d6a000c30b84ab0082035401e800122be16b422c403d8d6a000c89f84ab25fa010406a83270646082415340038082039c35a806f00ae0354001803d094a028c99c855f00da0c7c1b7809680db010435a80d5007a028c99c8803094a157c03f806d01ce01bc02b8003024e0bdc2b480010b0215dc99d87610d2a147c3ab80fd068e065c66a40a3807a01fc03684810146010435a80d501ce01bc02b8003024e0bdc2ad836b1e163fdc08885810aee0302088c0a306d63fdc0208f0b0ab600f403f806d09021ad406a80e700de015c001812705ee0c8c18f800708e2398c060c7610d9e1a540888757068e04640cb81a9111100f60518041007a0dac1a58349000e159c191403d80821ad406a8e3303721a54051905b01ce01bc02b8003024e046c01e80c11c02414c0e28b252629030602086b500de039c02b800301aa049c0dc8e330d2a028c82d811b05e20444279861f01c6400c18a83130ae20cfc009403d81ce00f417b8877114e229441980c10b3607c208dc0410d6a38cc301860905ce0bac17681eb04e6095438040a38d6a046c17980a28237028c02086b51582147c2ad80d509f211b440180e700de015c001812700da0cd418f85810aee1a5430185b309e64bc43aa81108147010435a80d501ce01bc02b8003024e0bdc1c880a300da01fc25283350d9e157c217842d21fe1a5408d40a380821ad41c880d50262039c00181b90d2a028c052c04103721ad406a80e700de015c093836b085a3c2c7af84f30221000e02080e70d6a01bc02b80d5007a0bdc00184ad006609fc0dc8e330d2a0b241fc854d05f2157c09887ed085a44c47858f5f09e6346c4df8af9188a29740528c2085f31ad425682f388da400a164c03301c212b46cf834b0cba15b41b58543266e116213fc4ad01c200cc08940bf825a049c13f831680df02fc020806f037205340de821f0d690a9e23682a6817f1ad402080d500de06e471992271e16200c1b5846d054e05342af820701ce0bdc05f8b64854f163c30b866f135e0b2205fc0e7008201bc35a8e330ec202fc0208f0b06d61ad406a880308da157c781806f037238cc913814d01ce00f47a98549242e0a9c1078832817f010435a80d500de05347198f0b0b0a0dac401846d0abe081c78180e7006a164c05f8d971d02301436783188233039c17b80c1023223e20dcc3e71d2904ae37e91ea81cf039c35a40f58bde0ed42f640e78082))) (q (q (ReplayFast.packedGroup 6 0x34dc39c8d4501da166a1d3c9970e3a3002076c371005203b21a7c003172604ac5ea804d0a2a107c21f850700f600e40c881bd07ce171431c84ed1a6e10cc39c8d4504ae09640ac85990482037c019823701da0a3c81c86a90caa24ca03dc0030b02184c2b08d371a8a01ec2cf83a709da0d3c00c80031a6e35142c083b50912110473a43b580061ec46898bc303263bb42f983b4869f0d3c4c343a78b02109a03dc0030c2615843dc87390f62344c2c0834d037a01ec4c6899703263bb40ac91b912ea090422f873d01be43b48b78eff1e1d01ee00187b90e721ec468986130b02064427c84331cc23bb40ac800904ae07444028241237208e422f873d01d603a48b7832719fe01ec7e089068257107c5c98515009a2f5429b812b0b420e9c2e284ed073a45d44c9439d873a397a1d3c57717aa265c6008bcd1cbe122422f842724660e9c7a045a1800604ac0c885a10b8a18e469b87391a8a05641238f2709122f22095d2ff0256264c4cb85c509da45d2095c0030b4218e439c812a8b4306441f3c3e7180114de001804d0aee107c5c9851517aa184c2b085371a6e35142cf842723723c9c22f84891cbe261a213c997084e2f322cfc0030f62344c0c884f91dda002421285f28a6f000c309856125fe0dbc9bb8d370aca13e46a2899701da00bc29a8964883f000c5c9804d0a2a14dc20f8bd50b3e2f945ed8be10c72064c90a459f80060bec5ea861f01c615843d887b909f2344c39c859b0032014c69d82ac8b3b3d545e442ad800600642b282fb1a4214d4555405381c6187c12b82590e020ab42cc825505da3d4c14280251a4247bc029459b931a259c4c945999666259c59c456189a6471a20fc41f0099151e07185268a771c24023453988e248e4105831f0a7a3dd229bc31317bd14be1b78577209e11c43008e63231a0c7a295d175172914a687f876b0d0e3a42293c471205241042f2931e8a2f48543dc4515809a11e617d861d0ae211e421e434d803200a479c837125520d3227fc4f9131913d600c82fb00523ce41b8834d09ea4aa227cc0030f721ce40c8939308650bce001920085270a4c17944d385f615f42b8404d809a2eda265ca950e0113260318ab2892f122456d9344809b0134221c3a917a90e7622f91b8869f1224793405980060162076c0ed069d0bde0c983b48563195432c8933217e24ba13fc6131e990166276805881db120479340598b8a34dc6a2910c809b12c45ea804d18062e5c5d48be30b8a01645e580ed17da05861ac839d1b4903b65f18b9709de2fd400183bf17c60c042e285bf0aca34ac3b9904d0f1a265455980ed221202a450c861103a61c5c5ff40ed81c62f8a054c3010942442450c405997aa300c2e28ba900b2110c5f6405998060c045ea85c50c3e35f45fa800300ca0efc2df8565237e34ac3b9845f1c1e116c03184eb01522aca026cba500b22f7c2588bd501c62e4c158804d238e0bdc0718257238e000c30f87b10866128468984c5092e05841b5801503262842026c25717aa013407685c517de134c5e6874306b2473a076cbd501c6095c00187b11a26171c180861f094215c40768e9d1e6d013612b804d0b8a2fbc0c983010c3e09fc7a684cb18021cec3a081c10f361f9c4cb80291e510136071825700990c5e8848aaa809b000c18087b11a2610cc30f827f094215c426584c515960132158c4b117aa2e142588b9301c60ac427782f7800615943b985bf1a561ec46898d1904ae10cc1808bd50c3e128418b84571a2207d417b8499237e117c263d199264e400a24cca13166a442424987bb15590bde001861f094215943b985bf1a560c048f78a13077e46fc707845f0746466480184eb020e0bda22bc301178a13e424c43ab979a2fdc50d83bf22121e3455a4317800615943b985bf1a561ec4689825708662f544c3898f0fd634443c691bf060e07d4768845f2332400c2758107264e0bde1d583f920c90ac612b80e309de000c2b2877308662f5430f84a1056218cc1fc82f7237e115c90542f79c4612041bd8a1315960bda158c00317aa187c2b287730b7e34ac4c787eb237e383c22f80632332259427580a99e4a132202cc00309622f5402c80a9171a2f6c5f281930c721ce437e8b531dda2cc412080df21da091c5f040a997aa2e4c05482b1238e000c2b287730f721ce4180870101c6187c12084a116a649345088bc317ce263488483bf0f1a2aaa158d1c700061ee439c870101c6187c12084a116a64934508898d0a1a2f9a054cbd501520ac42e28bcd17de0d640c983010e02187c1208f4d062e3002158c0030f721ce43d88d130b8e0c0438080e30c3e09042b884a116a649341ae898d1e6e35240fa82b11a2102a60548bd4898b34ec4c640a986021c04071861f04fe09042b880a90b8a2fbc9ce8b3c8153000c2e387b909421ce40768b53249a2b2c4c6405989622f7c5ea8b85098a13fc0018bd509de15943b985bf1a561ee439c87b11a321c04071861f048249340ad81d100b202a40318e0f178a2cd4254c4930f7502a6001861f01c612843d88d13060213cc263405980061ee439c8701048249345ea861f01c6128427785650ee616fc695830100b2018c7078a1323de263a02cc0030f721ce4380824102b2062c9268bd50c3e038c25084ef0aca0c0424c861f01c60ab4380830121e6) (ReplayFast.packedGroup 6 0x12f2026cba501d60a6404b82fb009a2f5430c811100320afc076856124fe00042be834f07ce344c69a8d2105962e4c0c9816102e90bde276852c85972f0c5f78be712062aaa15fc09709ea0446026861901d60a6404b8bd5037a0afc5c9811106320b2c2b083e71a6a166c1f78d4507ce34d40c984170866037c19685991e4e1df407b839b17910b2e17d83fb0595044630c8bd51786263418c8beb0222134c5f341118b86044427c8d451a623a8215fc619087e2f5415f845101da141c2b082f7069e0f9c6898d350b363df48f48e3685ef18642b08193087e16041ae82f7001a10341ee8353024e115c4cb84ed1f6e46e448a8d3521d1115e31081930ca20d3c1d380570e0e1e9429a8061008e01142d185a509a21bfc6ef40ed85f60fec07644518c3210fc5ea898d0322115c2838bef0ac213b4228917517d511464c686190b020d742288b3288af26340c8861909a62f9c2e18dcd08962faa15fc619087e2f545c78981032a0afc28391a70ac214ac4c086190b020d745938451822e24547e08125241e192a15fc61905f6134c5c885c306d6095c21e42ad8b862fc20aac2930956185c8af845908d211f478640eb8532025c0268bd50c322e4c15f831902aa2f6c5f08bc10326114417d80ea82ab0a640268619012e2f5407191f50ac2115c156819307ce03041b58d3503ea095c38082411f16055225bc25706d5129e8848aae88fb150401e42ad855a2f5222bcbd5012e013430c91f50ac2038c14c84ff082e0f9c1dfcd350b350c6617d85810f250afe026809705322e4c30c8bd5077e0c645ed8be103260afc228c561089749941f342bf85f60afc1fdc0011b010c6630c80e30956457c8018469007a150418c43bf85262f7a196cbcd167a34c460042df805e246a14cc04d07fe025a07cc619267e08fa04bc2990b5a025c21f8507009a2f541968b8723522ef45d985c503263edc69a80f9152a45c207cc5c507de35141a78d130c322cac69d8f2704ae03dc07c84810cf219d416f8fb9121d0d7606f84b6853316b404b843f009a2f5419691a9177a171414c8357a2ea2ee214cc29917790cb62218096853317141d383b50f1e1fdc8dc8f2708be120435382990d761b647cd42c18c32173a04bc097176d058612b8a952439025e2d6804d17aa0cb48e3809705822e345ed8bdd02c2186403284f908fa262c2868a0e8583025c2d6832d009a2e4c1ab82c117aa0efc30b91c706b90ec60c9845086bb038c18083a705c213e4250872d0ee6064c4c68a1108ae1e3418b43578c2e2f548e385b307610b060328394812f2f7c19685ad009a2e4c04b8bd5238e185c1d883bf01c60c0432883a707ce13e41f791bf09421d8c39687730f8a1fe422f835d08ae0c1c7078d7b08b2116c1aa83570902129c27583330a0a0fec285851308960e7c35e86a505821b7a225ca1722122b3a1d8c0e306022f141d384f909421d8c3b9898f14264424556806307fa1eec22583b0812f12ac30b8bd5238e038c04b45d19a560f9a1d5c0050c850d768e383ab132d0cb62d6804d17aa17441ae8b8d17ca2f6c2e2832d02c305845e044539a6a2d4a196cbdb05fa0cb43c9435d8b5a013418086170ae200041ca8b9317aa114c2e2835c88a72f342298bee86bb000430b83010b8e13e417083a70942064c1ae8bc3131a44249898aaa8ba3172c5ef45cf9b1a09b499f45cb8602185c6be45c9832616921cac4ab0c2e0e52196c32d083d16fe26a87428b67186425585b2812f400c397845f012e4daa2d9c0e3072b06fc801872f1e1a452c9b58f010aae00a41ca45ad8b5a2eda2d8c1d3097916be1a78adf07cd12de25b826d0c764a9a2d6c4430255000e00186388b43000c96e456580064e1a29bc00324510e7e001839e8a2f000c3b7451580061aa2262c00324f105460018150897b000c69144b380061c5a257c00322f51256001913288e7000c71f444180061bb2213c0030dd1107e00187b887df000c69b43e7800616fa1dac0031a290e9e0018564869f000c3d840058006001219dc0030de10be60018da2859712f493742bf85fa2f6c21e829d04ae12cc3d642b1895e0cea095d1f517bd03ae30a92ab01d503b630a80eb88e610f2074c49524dd01ee0018bd517422eac31c8739032e3d52026cba500062f5428a807b180617145cb804d01d22ffc0758bed0326145a075cbd50b8a03ac5f182b109da06444bc40eb8006091c0758995070a397c22f87b905f21ce433d90f102b103ae071861f09f103a60018bd5180617142c0861301da2f8c28384ed02562fb40c991b90f72117c39c8159048203ac074916f0c9a00fc15f890a825704ac158c9951cbe117c8dd412b8c2617140958bcb09f21df4165412b8c2617149bb84f881db184c2c082fb01c611c418a85390a8e41048148e5f003a0d4c1b79327132a28645e581911fc61cc49bc8f4d17e901ee0018515083e10fc2838b93009a0bec5ea812b00f603b41a783a70b8a18e427687b11a6e1ce437e87e11a8a0ac400c83b503263bb46d68598876b2f0c8a88bea856306f44c38993098a263424481930562196a1d3cbef03260f9a1a7c003007206440de834f0b8a18e427684330e72095c12c815904820ac4354828f046e219c750434f98022f341f78bee81db000c5c9812b17aa013428a841f00f60d3c1d385c50c72)) (q (ReplayFast.packedGroup 6 0x15bc09b80191ee61f6422f80fc826f3d544c9411186be145c5fc40eda3ea01642a38b93034e01245ea81970ada159c071856f132200647b9845f01da1f6407ecd21026d03b65e482470b4101ee1f3856d0ace03b45ce807b06c6065c0e081a280f715b42508a0b0ade087a02ac0531726069c8fa80590092159c5ea859317522e1407e8b9b0a8e01545d3807b130503f61f385930ada159c07e898306c6065c0e0818281fb164c07180290385014e5c981a723ea0164024856f0ada2f5416581110a8e064c0298c0317fe1714225405381c603f42e28003058e1ce437e801900a634ea07ecbcd01fa3002165c0e302e22e4c8fa8059009215b42b38bd5170a04442a38055058f0f9c27c83be80ab038c014924f1cce0dc400c8469121201543cf8f5316ed04468fa8bd5170a069c5c98193058e2ef4001873902220daa163d1f5034e2e4c0c98bd5170a0b8215fc209178d0a662c88ba4843f43e44c342098b262e920e1c56f0ada12846ed8a06834f01645f441a388362f220c1c41b174d04de2eb8ab08223095c26540fd848e064c9ae8eeb058d03b61ac856f0ada0e9c25086830ec6117c7ce84590902392408840a980320c5202cc0490b1a2e94024858901522f540768bfb0ada162c5c98b850ace01645db8bfd17be167c1ce899080b32ff402c8bde81db16245fd80fd0b162f1c14e856d0ace2f545ef813700122af46b9842503ea170c330846501d904de2b692f681fb2f545db83a917bd03b65fc850117e102a6024858d174a2e4c02491f517aa162c05480e3178e2e142b7856d0ace0e9c27c87630ee6264400c8d210fb22aba054cbd5170a16242b680e301da2eec27c899501c615b41d380a90a6a2aca076cbd501da038c5c2856f0ada2edc9a284f909421d8c4c88a15221247bc55784a9166d03b62c58bc680ff0e0c1c58ea2809f0d6c58a90550eb901360308a08809301340248aef17260c64027407185f609ac038802724c649f2038c26b0c3201c4006800123c6061c09b828b038501c61358619243a08fc034c0f9050e0a5c028c1d52036060a027cbd5170a069a024c07100fe0c64034804d17aa03b4024804f00a20afc5e54051809e2e1417b8b2d04122f02027c031271609a406f8189030e47640fd827115da07540e182ef1f7600640288418809300b488d81a3133a38540fe826904c624d47b6897d0092013c06180cb06463b2c6c540ed809a01a417d80ed004e0b2a076c07f00d20c645ea8071009a0bec07680fd0c3e15840d3c3a717aa0a6455740fd93022e2454f832d171d03b6071802d1c2a05842a491a280e301fc0268069034e00d407e80ed069a0dc479c938b1fee429c2a283f500e103b60268069063203f40d3821f17f62f545c282a7156a2a2c0768aa8843f00d4783826901be07dc1388f1f15da070a07ec04d00d20c640d38bd50a8e087c152861f0902095c2b0812b099203f20d3c035223626740fe834d12fa3c1c49a407f809a01a418c807f034e013418c8bd506262f1c1b982f6857f2acc6018b3b057e2f8a17bcb8517fa2f7c59b82f7155d0dce018826104d2037c0c4818703f60d760ea90b486270c4c034433f8d2e3a94143823a862f135426241a7809a446c70a81a703fa098c80d4293a236385420291cb020e402a03fc0351cc639ac2a287f3062e104c03f82931ce50cb61af9224859f2abc1678bc6863311e40344317806a14a47358e63085a3d72167c4891a3d08268db87b481fb00d49b180e3043e082459d80fd0902095c2398994852714bc14940fd806a03f2165c0191b6d0afe245873e834700b40fe8e15207a40447d2410382824c42034c069176d01fe06f807e81db13b43da4069888601a203fc03504c238c41348f07186604b41384069809a01fc0768bb1171a040c5ea8be515de2aa40318068820709ac22740ed976e03b403f8103060201345ea826b1cd2038c2d99349067e34a41208027005a120472381a301f219ec14391cd03aa09fc0c1818b057e05643988d190f4a0cc42d28bc2857f2e445c487b3153d068e17282e7059e070c0c1410381da01fc071804d04d6176469480f9052e1a2417781d50346060a076c07f009a0c048608001015709ac937407f97be2fec5db91f500fe03b40268b9302062f548e3861f01c64d8c055845f059646fc3418bc4820703b48fa807f009a00d45ea91c70602038c104821f020e05841d38bf1155e018c0814161a01607f488d821b1bda004a03fc07f176d02ae22d932708b101fe5ea804d01da47d45c985c70602187c0719363057e131c22f827f0ae20b2c18b85c5094201fc0b080ab1bb6391a165cbef0b8a0b2a18bcb3d24ae2f32165c30116662f0c24991f1268a391c250876314221eec18b42bf81c62f5402680ed23ea0c0401a821f0412120412b827f170a04aa153c06300ad05860138e47069e107c1d3894d00fe1e9439c8bc317921fc44c340c7818e2b22095cbe90a6e2fe2076cbdf176e03b40958b93009a05845fd429980c612ba0b0cbd509de471c180861f01c64d8c263845f02c24d148df84a100fe1d8c24c92e482c346fc5e24111942a129c4c840ed97be2edc0268bd501da044401a861f01c60a9410f8491020e2fc41d58063155e267470d8ec9066a2d72032c0650755044630881a881db0bf427340eb8abe0dcc1534097848e) (q (ReplayFast.packedGroup 6 0x2aca22ec397074e1cb4556845d159d132610e83ab00ad131e071861f1d8609442c18ea3059a09cc17491d71f09117675d8aa2868715e436e421da3ea0872164d1d308fd0a9e0b6921b02dd08762508397043a05561a18154843b038c250839502e208746de8ec304a2005c75182cd053e09cc15382ed238e0804251429f8c3e3de49b7933c843b1284071861f053e161400f92811ee606e46f882a7238e007c0f08c0520e6368410e8fee853f0e542508397024e0a7c2638b51192e14d43a184c8853f0a9c2e291c71a1241a42428a84824f038c30f84ad0066400c923925f09ba0a7c1a540bfa06e00cc07084ad003e493c05f856d08ba0b247b940bfa49e00cc07084ad2476367c05f874d219a1534093810a8613174418444cf8b86171464944cb9e024c22264c1e109e50556071858f02a901965aa806516f9131e10282a68757171459140bf80660384256924f0e9a01bc05f83ab02590dde2ac855509360dda25ec0350c3e164c071925b04c6096c257439581c60e542c980350c3e496c131825b094212be80782ef049a0a4475144a1872e014a248c20500ad0e568fa8490840f12b4801861f1ef23c34927820682ab05541ca449189221282163c0e30c3e0b1a254c4e500dd0b2672e84690592044a253c61720be15c2251c1e1039512861b480568933038c30f85790b160dbc00f8f0b0932413c887833f18810d0e30b82fd0685126600f891a8923018c55042b781c60ada14fc4ad053d1216030922e826f07dc09b436d8aaa0db223ec5810a71090e00e8242829f159c0a74207895a081a09dc3d7027511e6107893488af0bac49344558c324be2229c0010ed91146934865c889f15a435541178aa6045a225c57d0a1110e62c58528879f0f3c3ef41d583f60752025c43900950a962c982a4886713743d0441ba69e06fa20cc53d2565067e7b1819e859f007416744178b12172a209c3d71241035e1ea80d6881b0c046db43a380c20e8a1f0c2fd1e750f060008af2875f054c1b241279246049a1bac567203d03ae24d80ea86d3171462c41178a3e47248cc4043822e010a1b2c03d00a90c4e1ba834a8617170c4ec40eb8b16129407542c780c20b1a183c4d51de90b2e26a9390858f00143ba83c1075e3bbc5b742bd85f6349a112c48909162d5210ad2451cb506ee893881b1bb1069e948845883471acc28f86d68117153c045413f8afa0c7a079c61b09fa03ca082c61b05fe133c8d583e10002068a07dd0bd084d00f6187803d17bd03ce6ba83b901e60f5431a8de508a9036e183830b06a6117c274403d972604fc21f81a7014e04fc0d380db02e203ec194801d1ec20f641dc810525a200dc27583f91ab600f2082c01d1b2a3d6a01ec43f065206ec1a6801d059e37341ec83b909f613ac7b083f9243e04147ad8569007a401459d40fb827e069c06d8f6107b20ee427d921f01f60d3400e82cf1b9a05c410a832907f21054217808b03a22b345f4421587f20ee42758d5b0652265430a90f70079036e21f80a707b20ee400e82cf1b9a13ac1a680db17862f240c98978834f040c5db413f97260c4c09f8225057904fe0d38215020604fc5d9421586ca040c9888bbb1d8e122412c82c6834f0c4c0b882cb02062eb20a6c35b15a104e61bc8df481f70f6407d81a681b70f6400e82ff042a4a6c09c814d05d6036c9284139890a24f41b48138865b0d4c73e40ff832a03fa15ec1710c3a4c440e082bd001200048b4832d0b290fee9a283dd8f1e1d8c24491fc877f0d6c6b242218b162372062c0c503b2088203ec07d06e50ed62fe8414807b0ee427d84150aba10bc01e808b21161abc0ec8d4287570b940a543658b120702053c01d07b23d848bc83b9014e0d9215ec0011d820024187850905790b1e30e8d73058e07d46b4432d858e0cb21d4c57d07ae44d47e284eb07f239da1ced1351f8a13ac1fc8d5a8737118c3ca40f3879e148c1eb84fd01e50e2e1ad8d65272104e62ae8559003a0f6409c8faa86e71f2c0e542cb85962372189c17106250db601484a3024201ba112c3bb09f61d3c20490c7005e0894815834a86c700741ec92b91eb5029e053836c869b00741ec8f61077215dc8aa43138c3a0c4a07dc10501f50af62b6829d07d6177c79982bd21ca0d063358238865b0ee490f832309f60e042af431980324b02189c29d07d635cc106820105c60b9480893710bbe08e4363825485ef155403742cf859e159c86b801d07b2490c7b042cf8ace435c6a68f6122d224da165c58f0ada0a741f58d73058e083486382011b960b8c80885df04722e8c12a42c7853a0fac6b98fe9209509162b684fd058e35d48948341080e0912163c49b16f10a6629883b2843f16fc0ba420980524e3a0d1cd8f207e186c27e915f094a068a0e1cf5908a61cea0e0cebf00024c420d3c025271d068e37d85250d6e24c4358418385322fea09bc56d02fe07ec869823882232f0c2c78bec81fb13545a0407b80c2286202ac05300922f5402a807b053a2e942c887d117f60b3c5ef40ed84820be203dc0550412012202ac1a7027e2e4a029c04900a616445d291f517aa2e140d385af1725014e5ea91f5170a2fec02a80e300a6069c5c991f500b201245ea83e7076a0d3c69a87a30ee2346403d8bb70a8e03b42ce81110ada159c1a78d19076a1dc41f387a31a6a) (ReplayFast.packedGroup 6 0x6161eb9135220e140c2ac855b241a38620b0c13b05ea3ea20aad19f252d04e62c0842482633c5c1ef8f3722b6079c095cefd01e9045e1d3878f09163944562410784be0582075c3911f89039e12f921c8197073c7e382971ed9031e1ec801d048606147b040c5810a17dc1db40b3884e48c469587fa814b17144f0409b857e0122043d119039d01ee2c283711b8a3c2c291801900520bf403d909707e6379c202935b019602ca03dc9eb1b6101e62e28cfa8007021c0178003095a400c03c8409218e026c219834a80f3029400184ad200606fc03c8087005e01ea052c003095a493c14f409b800612b4043802f08120eec09c90c680f7081c20c8f0c809b013402b4079800603849884003810e00bc17e80030b1e129a001c087005e000c0f8840d003e014a032c4d50e6e38da001c0e30c3e021c01782fd0006162c1bb930d094a03ac2ad93111afa019403c8db3052615e415b40798006088402940658006088475c80528007000c071861f010e00bc04d931100f20a7c206849b094a039c0638107004205542af81171f5a41f41028c97018a01ec0528064820f021c017840d00f2006c02940c781ce01e414f809b0006038c043802f05fa031c6d982930255031e14f80e32622041c60682bd187a314c1828c5a818b271c66c8b69128e339a052c2c714f225844a38a868137187c043802f048a026c14f840d018e041c01081bd014a156c23781170f8e199c1e0824b21a63ea487380c4818f038c98880c7063904ae61e8c531896269c1e28a36818f094475180e31d860b3413c409b848a0a8c029400381c6187c043802f05fa04c46d9809b02e201e46d8829f0936129415282fd010e00bc09880e31b66026c0b88079053e129424d84812622000c30f831d02aa157c08b8fad20fa081409580c717a904ae04d825901c64c4403c861f053e129424d813102e20c740aa855f1f5a045c83e8205090204aa063c0e30c3e0b1c4fc89ff018e119c7a585a08137000c043802f01c60bf40988db30c3e01e46d8829f09361294149809b054b162c2bc83348137038c98882bd0c3e0c740aa855f022e0e9c7d6907d0e5a026c62289a1233a41aa149c4a5010e038c17e8db1005e36cc2c981fd054a0a4c8d180b881370b1c5194003810e00bc07182fd026236cc30f809b02e2000c2c583770af23ae498684a5066b03ac2ad93111e620ade29084c7066a0cfc5ae4003800601e463940038262021c01780e305fa36cc8fa80e7072e026c15b8481009a0da45ab849500050da612c847313650c7630f82512322131a15bc1bf056e049a073c08701c60bf46d88130813704c418e80e7013630d2073c0e718e50c7609884bd010e00bc17e813101c64c446d98a2906d2323a14fc087005e103407193110c3e06fc801851b0e5e14141a585491e7e10620b0c24b047504c60298079810e00bc2068409076e35d414f817b09ee027c56480b900f210d40988ef8820f038c043802f05fa164c152810702c1031e4fc853713fd0296043802f0936129405280c70abd0c6e0ca80c08263021c098802f0812431c1dd874f09ee0fdc0658ac881370a7c043802f0812237486383bb0e9e026a164c01b1201026e27b85671592425c04d843507ed0a7e043802f08120a7a15ec36918910aa662a85c118b102c605c92b7016104c604382bd0002021c0178371057a399c2368469089a04c2110c221010d026e043802f08124a6c04d83bb055613dc290429f876e0eec78b83d109ee18b4290849b169d091604388dd010e00bc20483bb0e9e0edc12284f7159210d4316849b08d60d2c1bc84e30a423c5c0a741059ffe17a2073c59311ba021a05fc46706a1021e04380bf0c3e038c0f89021020a039c08291f5017e07c4071861f010e05ec8ae845127020a3c2758ba5053e4b145db8b3713220aa45f4821d08b90a7e08291f50c3e02fc04384c7043a0adc8ae40e7895a00cc0738f790216400c15b84f1059104168fa80bf03e2038c043858f095644fc8af9003263613c418e84ca81cf02fc08290370066038425680870b163ae4718829f247625b4933862d00de039c89d8f0302d904e61a584f702710106071861f00810aee2e08c708547005c98d40bf817e2f5213cc199095d026e04d82a3253600a400c837108760c6c6c5840704f1021e043805303e34a6c15182bb037d0416151929b01c204142b68f79064a1162082c03301c207c2043cb9300a6187c17e80870b16041410e817b22ba43cc14784eb08bb2ff45fc8313873e2fc2043c05301c60c4c0438bfa86271144071861f02f60c4c14b8b37174a194412c8be926a6370412081d10476072c13982ed04010c4e02980e300660c4c7044451806a187c2c980e324b6096c0bd81d520450d260c8853a8627002414f856d202a13dc2788009000e12b403791d30c5a2a64010840106250a7e0048007095a07c691d896d1b3e101c22884a90c59021e2c784ab0c2e457c043845909ee0edc1a48f011be905562ad925f1c41049e0df81f1200502fe07184a1072e055405f81271b7a094400b829f1d450e5600b891c843b0bf42c58d7c82ab087454b91f501e212841ca8171072e0554264845d0932131a22ec4a10992117424cd0690745117610e83970942055426483ab01c6187c22e8585003e12647b981b908be09045678aab0b42))))) (q (q (q (ReplayFast.packedGroup 6 0x104a045c0052732325a038c063004e187414e81c107e20fac0e7822503a205fc54682390e721ef2013c02717bd0116134803101be0112032cb1900ad01160ea828504e1009e031818300c60114080832900e2009c17d8019017a0c641158dad25a201941fe8117152d01960328057084a1102032c44d04de03ea022c0630652011430c910500e101160318045012a022c590858d00ca046a045c063008a0254045858d00ca0eac24483a70f1e111c3b1833300ae0e9457e408b80c6011404a858d00ca15dc097801d01160814212412f80ca0bec097827f0912347c530805f24663382097c4891a3e08142068056812b163403282fb065208bc09790f3060a02540c28a9b07fa045a0c2c185022e015c02f8a00830b0ca421d80fb80be0014546848b1701025615a8329025e09ba022c0450306018a022c063065202f4097818504c22c8419489df01f6015c02f8045012903ee19480fb08750ad61fe83fa84df4e641ee800500be11349a24261a7320fec121c005026f0ff402f844c80e309ac2c882fb087a01c205ed311026e081c15a40658c3a0bec269806480c7018c55740659b9a0ae2031c06500b2018a032c24300c6019430c8715175901961218caf00c6019412180bd18c908be80e858d01be00c4134826f04c20d740c340bd8b1a0bfc8798101025e0c148a6822f097e33045ad837f1376295465d848d017a074c48292d5127d08be06f8031059d018e1218caf048601941178cc319461f541d3806321a908be121806518ca32bc097818519862bec1d3822f21a9090e121809a82370c2c685811b19c50c2e0318bd88487090c5db42fd84b60752167c26908210aae2e08b8284874a6c2c9803520fe0bf41558a1504862642032c065013705c404d42b98c3a0a746a7843d1d56000413190a905723f82032c0650b1a070215ac61d03820a741678d7307d60ad40bf823880cb019418581c12622164c1038c60861704dc1854065826e019203bcd3d05ea01da09bc1c1053a04dc6b9406580ca0c2c0e0931107e20c642c9859116920d9c62f872118d1019618581c12622481c2c983eb040e11140e8806513510c2e30e81c1203a4c442c98d7307d6003418581f704560ad4365445380be3542228c75b0eca4caa226c3e914f50eae1d58afc888b017c504444180be28621fecb230b822c5a1a5c3fd069503ee07d8d02808b0e9c3b18709008910ee21d85c114fe04bc648443b993604bc544419793c617044ed409594f204bc6454045832e0d7c0228095065d10d602f85b0876b15cc1da85ea81f70d7c07d422b86c608aa219cbdf17f2264459b8b11176d10ae6eb8bf4830705c402a804917aa014c0c18bdf155e35645fe44278b82106650a921117e110460c4827115da04b42aa84db25cd0d9e1b38cb0825f00741ec8f6106c608ac09783b908220c942178088825f0f647b083b90a7e04ba07dc19700be03ea121c593006a090a209ca45191a2dd42bd8130881b017c5304243a046090c83f43e98b822a121cbc5c113c103ee05e80fa86c700041b143678282319a185cc65028232ba117c05f1415085e02f8a0e834b018447f417d8616270a016cd07005901de2098f9f1a7900b603b80a1185e037c0fe802d203a073c0e5903d1eda08bc0e8821721720bbc0c581a5072e055c79b8d3516320f9a03bc07702e2026c03b83e90b22012203bc0a10282000401680df172607f4708901d039e072c03b8f6d0ada40f4117822903a2085c17790b9209205f40c58397121a3cdc1dc836709d6191c0ab87371a6a1e3c1f3844516862c3a202c1d112910e5e0fe802d1eda4adc8e583971c3501e603c8cca82fb0a2c14090b8814307f4016817d12fe15b42c687d1039640f414b8f6d042e0bbc12d9049014206020bec1fd04d2421c70a817d05064e6a1f4cbd5170a0fa21f2c3e5027d0fa65fd849717f90f165f683c5177506162be8184878b118c34141138aa6156425c8112819742448cc407780ee383406f820701950e5e2ab814887230e44000928685fb164c17e837108a6357a188c58122ad04ce017840911ba0eec8638a930ace447404c8433083235341888132848707d41fc8242825f00740978f6087230dc4733929b1a1d037617280dc837f137c337407fa2ba13dc27880c5037e01fa1bbc3d326510da62178fd48697018c68f91931a2d0c76075830482c303ac89a910707ae058427880c508d20e0409f40dd85da09741224077a03a0c740168b2f03fa3f7c0e5903d1eda100c10b8077234203720f3c1e707be3cdc3e5902e866f0ee46ba9129211a1052137c2610b1a09bc80d8f66866b10ac02d432ba23a35d218ed01d1c2207f4134856d0396421c3a4823a819707f401680ca86133c64262408b803a0fa474581e701163cda182cfc5220e0b8e09d82f508290b3617182eb040240f2121c05f04850b1e29f8e710a050b0684c8672857f0d6415242b786b60a961a78d1906623bac184429f8d1a13a20ddc61b0f16116c0dd866d0a4a1f5a149c02d2691091686990ec823b001c9a5811d0171090e05e8713088108861eb8fb08433162416091711b1a1a24342917c840f002422592c083e30cdc10c82eb22da104a075c3d701ae03aa0dfc61f0af611ac12586910c9504c60988e1681eb3c5c79b83df03ce03d20dec3d70afa00643c4832b064d) (ReplayFast.packedGroup 6 0x3924197804704ae1204969811501ee2c247418b7082e7331c6778cf1078633aa0aac9b5135245444db4153a21a2b540aa8c66824f422438c41198ab2137c36a911481b300a400b858525360dc41c88e67091e420c27083ad01b103fe12481ae816715e412481b102d9024e2c58585003e0b7c1b792371d2a123c16c83f51e01017665983171959011616c8de7064d00d68fa805d006a007c2c281b904824c6c00180451792187c0718f7308be000c5e6803b178901768fa80350b0a007c02e8bd50372090498d8269008a024c8e381a5142d017630f80e300ba3dca049c61f01c63dcc22f8bfd00762fc202ed15d1c2645a41924045803e16140dc931b0c3e0c040f08f3100ba41cc80081eb0b4e3fba01dc6bd0b82458c1f34035807600d2020c1d7035a462201dd1f504d2038c18081530076005c69082a304de0104022817b22ba4a3c857828f052e13ac07f8093205a2ac450b811917e5024e09383591aca024c05983c7098a114c55a40b3955a017c059412797de0e7c5f340ff802e0f340dc806f84920bba022c04504e20d645f5404597aa038c30f812706b22fbc0228aaa8083038c30f8bbd15462ee40228bd502f64574947828f09d60e7c5da403b976e01bc14d803b1f0205ec14b90af01a209a4071861f000605c4709859522860bbc0eb9189039605a48738993142e2fac07f8ab080770a6c8ae84eb02f60a3c01d857f06262ff201dc29b22ba13dc84c8bb7000601bc7238d650e861884275817b052e0a3c85784f101a20e3c30f81711c2616548a182b105de01040eb81cb02d207d41088213044605cc8009365054a1f5c233803a8127024c2628a1a854b265c1cf898e8537000c5db806f1c8e09a4071861f17aa049c13882512322471c152427197aa285c03080b2824f1884093848106c101be30f857900de05ec06890af052e09c45fc406f8c3e15e45db80e305362f540bd915d01a213dc11a84eb17fa0a3c2bc839f13222fec5f881e10d0205a4111835b08ce1f3c38d875307f234641db9173066217dc59b848123a63a0c037429b81c6187c5c282b713210a6610992c284e309448c481d703c24dec464426f81c6187c2bc8c1d079a09341248aeb05dd09ae2f483d11f5103fe228870b01fd02f65058bd5017a2f12134c01b01c605c40b3817b03be072c7998249052e446422b82008197451406541bf92c606fc23f41b3836636bc60e83851b32397c75e8ed881e71a7c30784710a1e3a4c6c580e101e6379c218912307e61b241d985590c8a1304342839284c3007c287425b95f6330a117c39713b108ae1558b7a844b017c1f480928417070421141f7a51e07ba0f4c4cf03d107be5a18c8c83d30aec63c41e394e2170453441a18b8617046684187852e06820bcc41f038200120b5c1d702d6083c0e341678592077c3d485690af2059c7d781cb047609f40f48178828744641778143030d075666285c1197907061d18bd48313062480041a39aea0ee4894908f0aa610520c4c6091fde156c8e1907c830f41941b48de0830b32c44e88b7319fa1d146774183888a2a8a0c0c2af010d05fe30a829b0dc204ca0aac225088d04ce0d186b8826307bc288412f842e2aa208dc117166d041e2dd86c100b5040e0308a4e80ef01dc83182eb0da504064e6895b13a227541e189bc81f708ec788823c81e3062c06040c7869e031c1f740ef896e08da063cd451a32120a05ec0611a6502ae001813280f70e4403d409d8006031a04dce0d06c5025e3068106812b3ad4013402d805a009a045c7fd0f222b52039c5c106a101c694d8677067a04ea034c1551a8d018e07583010c22160423882990ae20f3c06b862d029e138c06a820a80a3124c04e40458b8a0d2a013cb93004e2aba018c55707ed009e0138031166d009e0138053004e018c02280e31fce0142031cbfb004e018c0298045004e0c3c03480e3000605ec80e829108322fc402f938505de096c380824504822fe404b8d5108ce159403980ee80d3124c30f80e317fa170415b87af17d226440bd8b4505fa30ca031c06900c6009c1878bb717e2000c18e406980c6009c187806900be2edc00180c7142901a6022830917f9018e0298026808b009c01ac003178d009e01a8027030500d6013809a8063037c018402797be009c5574031806209a4022402780c6009c0288063004e0ca45fd8bfd27320fec002805f084d009e0138035028209ac30c823f243a16440348141015500d65578063006a009c0388b5b04d200c40a08045a03a022c2b692f5047601140e587490301022e13480310312061c80e90b5012a09c201ac02700c601c40a080350b26022c59b409595da0752045cf0704d209c480e8f1f15da0d72038c08b179600d42c9814100e2300c3098bff157e158c3ed800500be28640988e8517e9022e5e38141012a022c5fc4095806a164c24680f108c23e1c86583bd06a63d7c7fb90a70a8a15647b7408b8c2601c62c9803524b6096c81181d525e9018e081802780c6060c0138c7f004e2b9403180710116014613586190b22407495580f9243a08fc1438050811716440e04071804e018c04a8071186609a4112825b04c62d140fb81d5151a0bbc0e6800503c61112038c02700e2022c031409580c6009c038808b0b1a0bfc11790f30865022e04583fb0789022e5a1808b00be)) (q (ReplayFast.packedGroup 6 0x1d202ec1cd008642bc88c801705fe36b430c92f5047200340ae90df1f7a04a2022c3cd01fe42bc1778297039a074484b80432116404488c801705fe36b40fa8035210203640d980451a720ef484b8081163204dc5fd8bf924660172040c34f1a2601bc03dc11b178d01be5f18e5b1661011630c8044805f425c0098035005e07a48d4803506ae2ec2017c02f02e501163398127047100be07f90af223200d400b807b008a0bec011802f1a41011e0308bd4805f024c05c912d05a2073a009c01b00261614017818300ae16140f7402f805e004c2c280010ad242bc023806f0102446413b82490475020600081cb0086059407340138026007c023801b005e020403780748103007c00490af0c324bd40f78057030602040fa9119038a03041248f1c810300240e5804302c6039a021d0af01ee072a009c047003600bc009804301be490403ac18303de015a021c047003600bc009804300de060c0fb805680df02ac0f783a70f1e2ee498b8bac808742bc0f7834f00ae1c1c0c1804303ea446406082491f1d010e0c190af0396073c0eb829705de09240b68455031600347b680bb130a010c5954013a15e006c0b88d3920ae0ef40e881d7002608d405982ef052e073c0fa9119027a10e403780df04164baa037c06f089a0ff409b822b067602da037c05700ea0172009d05702e2004c0e2806f01be49046c692f51c1200cc0409103054d020682b9081044e4c5416d808080df004c0fa806f20ae074469c83bd2102006c0b8808705ca404484581ff054e08ac22683fd026e049c19d8673016f08540cb408780de415c00981c503ae42bc0b8931505de05b40c5827d0472186410080ab017901be00981f5210205c403782e52022422c16d81ff054e049c3398081010e037c8184087869e344c0438d1080df07d482b931501e205b2009d05703ae074469c83d5077a4204857801b006a073c14b82ef049205b4812818b05120a2c0378013016e02f4055844d07fa0cec4c840bd84b608ac24591ff0e863bb45fd40b7806a420482b81d7215e073c14b82ef049205b41459025069e344c14480131a720f54037818b02ea021e0b892c48027415c84080df2482004c08689171f2d01d608b84250c822a6a037c67321321b142aa8f8c80bb2ff45e484b31789006e00d81df215e425c00083c10396059c22b806e805f011c01781e9006a46a41ab402f8b0a425c00f8585010e38043f2906d0316093401781ad05de017414b81c8805f00d42c2801f008a021c3f28e0102e23b14107820504360b9c0c5906d05f601d41b58257005e037c692814b206100be017805680eb00d42c2801f008a021c3f281711c023b14173820f040a086c836807503160bec1b58257012602dc06f8d25029641e408440b78292015c05b81c0812745e4207408783ae077400f809301660bbc080801f012602cc0434093806a161400f804502e2024c82982a7031626641728289051609f400980bd00bb07d410280c08027075c0ee801f0b0a0bec06f848700263494019814b00ba043205ec205083e011437280bd000a00be0e0802f1ed902f610281a50ce603bc8de80bc812707740eb824905de024c080c1ff02e503be06384251701024e124808783ae07740774075a27604b4983832680bb43749518d8a808f00d402381df212e415c0e58579135a31f464181f518f6170418d404780ba00d45d890af006a007c82b81d7008e02cc1778297039e44640324047806a34e41de905703a2021c03a90530316011c0e781f516320302023c0350b0a34e41de905703a2021c03a8171003e0a9c172905304fa24340e28047012602ac032c12f00c9024e6598cad096632c2023c1d11632107c02380df248204bc24a40479632011c00680571eda04ba023cb190652021c90e8047030a33c42598cea80eb00d482b81d703a234e41de90af04920bbc14b81cf03ea439c58c841f06361c4453380751609021e4e889cd09662752040c2ff0b2a384c1168013006e436c6f7810d09ca362a02ec03500ba32044d68c7d190607a4040808703ea030418d818b068631ea043c421051e46a41cf4081990613146369271147d01762c280870102425c01a809300b902060408035010e007c2c282fb02e2011408090530fca0a9c0c5899903a20b94081814301be36a20a1c149040a05e438680c0820305c412481011c020f8c7624101849a040412481d7028605ce0e08490820732746568cb1149e0f0c6594101806a021c0b8820502023804762805d02f200bc23c405d82060172080c205049a092401a81d103ae0404177829702e6387c18d41038206327207bc1d701df433c17740878b0a425c01a8585003e021c11480b30372414c3f281ad03ba0bbc97580ef001a03da077c2970316081407741b9806a161400f8087045206e410842298aba0df4247420b849a007c059858503ae2004177829704ca082c11f42118b0a007c17d919b049a021c2c2801f016605c40eb880105de2bac105c5b71cf610dc19141b9801a037c07bc0450652103c10285210415021e00f8585006a05c404382c920a61f94153818b13320b9410280f70182003406f81f500ae3db40e04087806a09341248081040a03dc1148057010e07020b9c17314cd06969af84bb1ca903de4e78ced008f0d3c68c841f0dfa1c2c1af81951d2e) (q (ReplayFast.packedGroup 6 0x37ec00c862c80cb457431680e300ea1a2c12f841a80a304ac0e640198c3e0344071830d23a6016a009c991018a002c03580bb05fe01448f780df002602841668b93142a0064557805f07322f7c001861f02f645749a39021178e019414b8be901321334060825d036a18b2028c013015a2abc05080bb1726033c001861f178e006459b806517d2105c5fd92c500a1033e05080bb01162f7c50a801900be0e62062c0a1174902b6005806a8133047c09082ef0bee076c1da83b680d71bd45f84013932202ec00980a100d6000c5c98bc7174a4574943934701a2187c910800b17fa2edc2e080bd17e22fa405f807f008649ec5fc830d23a603145fd846700b64b1459b809907f202b48c081cb080a1d7204cc3b723620472035cb9301422e9405d8013250e2f7c0358bb680971d3c20483bb1526140c04c8543009643ba035c0bb16da002c035825b158e0fe4231800b12de1bbc1cd8be9045608645fd406b8b8e2f1c0358be9073649ec5fd40c584ba4aba061c1cb22ee073205fc383039a073c0f2911880f30e0c0e790e70479004e009800100221e4c2c78b930b12038c00480a1001602fc6278b1900f233b4657844b16fe31fa05fc00b168e050400c89908027004c05d8ad7028200660058bfd176e170400c8bf08177002c5a340138026029600580a51385004e07189cf001602ac1cb814113be27644dd839d1365002e00580c30016066480780128017002c5d28055800a00f200cc319037a0062005c055017e0154807800b0027033c84f400b80aa066c00980c5201e05f434081e113d615fc48e84a3039a05a4700800b1f6646d4870825326423c7c7f986ad037602ea067c2950a3103167b1819f212e0252009c055018a403c4ce81fd0fa2072c0f0801302fa41248da81ae818b015405fc005017e0e544d240c3a3ea00b2060c025093e042a05fc1ed18a902f630f806480d70d640c98c0f1aca1ce437e87c116a6055c7ac81750b4609d403582a104060b0c20e874a8177277c4eb89dd139e26ec8f289b2814300b401380e3014102e61c880aa8033006422540b79a0a33bc65b846307420e6c66b40b3877242c41db40b189860ee2049c3b7077214fc1ba408f9f8a441c11080eb02c20b8a045cf3701ea0f7c8ad8f170a3e40bc0f380c325e101c694d8071220e11d48e840879542017c5034081830603f203dca0b02a22a9203ac49d02bd01ce1e5846b02bd01867db8d3500c10196071819308a21ce4162406183264e4c224405d990a0bba026c7630f1e0ea2023d135027649ec0f84045850616f2021c0c509e224ea01dc247007501060028b92802707740c04005800a0bc4009401fa0223e8a009c005053a42bc009858304a246bc7ed8d7300120b540b58fa321e9004e002861d215e0a74099801f00261b9c854936c8027001400984b0806b18742b8801101d1007e16e8d7280270a7430e90af07d635cc099817f262a0d02002c171000a184c2c18251003e384c857801303c246448c481b120e9004e12885830c26004c01a800921ea05bc2d588c88027094430980430026002476191af008a19948fb82b31b7d004e12885830c2643d4009816e803f0014128801f0082011c0f089eb231244f48d781b1156d011e0028251003e307402085830592418401a8009215e43d4059818b05de0a5c7ed825705ae0b5410f80b1038100d602082510b06184c76191af052e0a441778f850d1e0acc8fb401f800a184c1288583059241848c88043003e00d40a08ec3235e095c14b8291008a45c404b82ef03ae46240c584790382087a022c251235e3b0c2c18613008900d600282510c2646441028bd5000a094401a85830592015c0308a0e808b4c1415986d50ab24d02021c2510c2646442c18017079a03fc0b781dd11920bbc08c829704ce1a6200fc00504a2184c8c88171003e07a46398171000a184c1289191003e160c164804c803f160c00f87e520a6004e153828b119100160b8800503c215fc00981cb039a0a5c00d802f02d2083c100402f8afe092414c9000803742bc0f081cb0afe07e488c824902d206c48c8844f1f523fbc9944013800a00bc83480350026006c22181c100f2015a017c57f03c2005c1e68daf031205ba00dc005002600bc0f09069038215fc01a81710086007c3518e01003641b4126818b02620a5c8b281f5060d010e8d4808b177100be01a8bde803715fc0f086a31c0240040f58ec4802700140f0857f22c2072c1c181f5049205a40c58bd5170a0302002c0350026010c00d802f008a019402384630e1e00141128aad156a01cc4f24045800215ac2b38db111ba01d4022404380260c0c01a8081002e0f3407f9097011e0bfc0218dad215e07d41779119052e404484581cd00ba021c0a09381034613ac03d822b026e085448f81d4811f05cc04080ff079a42bc1779119219d02060098035003600bc0408065008e118c12188e8810f283c5ee8be1163202fa040c02f002600d40558045015601d6023825b029a2642023c3e7074e34ac3c785cc808b2c641d3898b077e2f02017c013003600d4102802f074e015c231808f17a900be0178a0f008e015a017c1a103c633242428cf48027004c00b802f0ad616140008d2100ea000400b81df0f5242ac0b381450396092406792c2805f004c07f802f008642bc84b9119008a) (ReplayFast.packedGroup 6 0x50e000921c82830004876413f80024bd2041c001010504e60009286826f00048f6413580024712098c00123ad04b600091d2823700047044111800234ba085c001248d01260008048821300046904103800237ba079c001021103be000823a819f05ec14b80cf0e01038e1a283b8818f0f442fe83452251014602883b8815f00040e6901500a23bf41354051876e01440e54063800213c42b485670aba018a04dc0012621024e123843480f30004309931100e20f5c89a80b10ab6146c36680b3222e01e203dcd6d076d0166000823680a735341ec920d016100fe00086130c6e00fc34c8fcf05ee03ea01ecd13018100d62048031077500b6057910b1ae900060008abc801b04c44e8400181c62f7c000800d174900060028b930002004602c800982662fa2000c02d0022184c0008e130012024c1ea91690136001401e80e3040e2e4c01a8119012a03d43cd805308be11d408584eb1aea101c205807a80a718d40a783530cf616a42e48110806b0964096803526ee2fa201ac00901de2f1a016c141176d009e0998bb2802300440a08bb9004e0014008814101c6000401a8465005a194430c8c13022603b408183af048e46a439c848b02b2384c0c98110806b05040088027000a0004232802d046a0162016c103091a2eea013c00d00224df2006c0e3001a00b48078199046642bc177829704c607ec809823902ba071a008c001001200d40138011018e2f22013c027006a00040048bff091a031c080809502062f24394870908be18d473383531326411c573818b032a095c78f8c56806b009c0008009018e00d423280e301da040c39c848d00a62ea40028967172d014e901802c806b2f1c008c0110002488a013c00100a603cc08d8bed0c3211940138111006a384c5f791b917a9046e0798053001a002448d83ff1796009e232802681e7014c000801117fe49745f5405380020034004805317d6246c08d8bc881d7005c10b806988c601a2070c3f7016102a68da914080cf0cdc1638031876e447428e803080bb0f0402e4063837e0f2a029c46501d5009e2458102801f003c34e806301c60984029400f8c2216042388003015203cc00780e320821164130853d004e130426c80670c89009e1498026801f03cc054847101c23f2400780630a4d03ce09a8c59015302a4079801d062903ce2c0800301e600249884135800a0d94002806300a5019e238900301c6160418684d922de093c03391d681bf346406040dd81be0372017c241005d018617781d90185002e00580608267002c2d74069801601a2098c00b0aa104b600584488257002c1a34127801613e2090c00b05c1046e00584248233002c7db411780164d1208ac00b0a29044e0059174821f002c7bf410b8016351a081c00b1c85040600583ee81ff002c2ed40fd8016177207bc015039607347d78457052204d410040f58016045a078c00b07f5023e001808e818f002c06340ef801604e2076c00b083d017e02f801681d7002c54e4049a21215ac84b804881d3002c21140e783ea0366005817681af07640a2404985fe15bc02440cf84be0bba062c00b0b2d0306005834e8077119401d40bb9a6a02b600583e68143002c0769170812b002c1d3408980160bca043c5730c3e0c042b880e325ea457404c8efd0bfa0f447fd407785de3e14122406781d611f202bc1931555013621680b2807300648d98088805f002c17c401b80160afa00bc0570017005c050800a802f005c00d800b80162e9200dc1990036403c0c3401ba01e459482c905c801700145c9802f00ee019c1d7800b0036005c9c8872d0f1e00e42e68b5100e201345ad403980362dc2017c3af00ce01dc005819127221c248238353010e1e3c396802f000a05c400b80390116025405580a5825e17340c14087802e44d488383d70a06483409f407797aa0ebc5c2406780ce0014029406780060ebc0028095002e018c09d82f500cd006e1f8801b168d019e00b913507ae018c06b83250c5a04ec09f838100ed006e1f880170036019c96081610895019e00b801b251e0fc4033809480d7073c7d38ab680cf006c01980df1c11006e00b83f100ce022c00580390036000c0558071004200140438c3b0732313a00dc00907e2005c03580bf01ba006c04a808f002e0fc4005803900d6002405f80dd0036025489a8047220e0f5c5c9825d05ca001c03380b12292156408983e509720d4c8e08115174a0d24056409580ce0294005406b80d60252056c0ad00150256033800b174a0254056c00527222e4a052cba517264e4404ac00b178e0efc5db406b802e0f5c059808f0ab602c2033c017019e0282017c2cb0015005e012801717490096050900f215e06640334017802e001401e806a802f0ab45ea401385ca009406f825d023e043c83381088017005c009800b01760af200bc013014202b40f0857f1eae0292009c00b0026005c05080cf212e3d8c0604017801602ec154808b0027004c00b80bb1349004e01780c5002500be00b80bb00160aa200bc02f001600b406780c1033a3d8c0cf801702da025413d81fd2171033e80781e10afe072c0e68fb3019e37440cd816904a60622067c57f03c23fc483e40c5802e4a3a060c00b045d00be05d800b02f6034414b801304f20aa425181e10afe05a48c4802e817700140094099a2ba)))) (q (q (ReplayFast.packedGroup 6 0x184c09f82970002013c02f80b30aa615543ce8477000e005407b81d902c2434c17782810c9100564ca80f11315001e09580248003014c194801b006201f40128171059a006402a81310002457427b8015007100068ae84f709e200940b882cd01964084309813f052e0ca403e80051726001c03081cb013602340fa821305da0f4c8d98001061a11ac1209003070e070c06a8dab13ad0186309802502e207440ec816100ee095c2ba8074800f457427b80cb0c2604fc14b80dd000e0bbc8d981d90119001e30f812d093e04340b1825d000e035c177400d820235140568d2b0106173400640318032006c01d8025000a2e4c1948055009200c403080ad0202030469a8d2b1a8a344c8f580830b9a27444e68c6f13a9020e0aa89ac80c3006c01280550c2604fc14b829100c20bb412581610502020c2ba8077056645ba041c01b0c2604fc030829705da058412b8049004a00145c9817101b207d40e581d100eb3024791403186ee0bfc01281710c3e03448ae817b0c5a018418682ed027a01942ca80311c2611ac125939e80cb1a4c2de4031800a05c42c38d7e8057187c096825d093e059a00cc01b0076186409f80310056457427b801906ee019403040198056457427b84f10c3204fc14880cb004a01540b48297000a2e4c194817100fa020c03a814b00ca0514059936501f606fc26f82ef00320ef412b858903b2072c0fa8d110e861cec3968d3501b60a347aa8c948107186409f82910aba0f4c08583b7011a12041fc81d103b20ccc0678f950eb901f6012817106e63af485983b680570ca4012805502e2013c01580b300fa020a015c619027e00940028b9300aa0124030825f028602441208287050a00ac0518167225e0fe4240802d0666072c2fa875c80c30a4414b8060812311ec30c813f05220094002832900aa050c12a812501f20a1c048838f01460fe404284e90902037c19940a3804a01546ba8a932699020e0128055009e186409f8291000a0ca4059805f0aaa0284051814304aa020c07c81aa8147186409f8291052e009412b825f05de076407381ca81070bfc012800502e2095414182ed050a026c02d8037010502862aa917104da086425a87190206429433940318c3204fc14882970036009417f81711bae025c17781d90396030c07b87cb00620ca401280550036013c05983bd007600145c9802702a20e2c4c64027804e009202fc02500aa1054195404f8ab60f4c05840318c3204fc1488297012e0bbc0ec915d019613dc04683d300e5006e01d8025000a2e4c17f80530c2600c49a3801b0ca2375c04b82b100e604dc9a38613027e0a4414b82ef00be009404080bd009e2842040c02501022eca02fc55d22ba13c406680b4809f184c09f8291052e0bbc068802505fe02f41c58173131a03240698aaf065a016a00dc03122ba13ac0298613027e009402a803b051e28545fd8bfd000a2e4c08b8bf1176e3594056801b024204541e381d306aa1f140c6818f0db603f407f86bf0bf100c601d803117be03c405681011a5635142e68bba8063009401d80530652017c309813f05220a5c0028b9305fe375c04b80c303a2028488c901b007600c401280050ab2154c5c98329029203242a5812900f60fe4051804f159a2eca051c02521463c8c12b8533026625ea04ec0b7191102460a18287012100c601280550162038421480312251024601280550aa6152c160406f804a0014692802b01e6047c0104067804a030468981011a8a02b4695806f01ea1734595405f804a01540334053807600940028b9300aa2fc45fc8bfd18de2eda01dc053007600940028b93012204e404e813300bd027601285770146283c0b589508123014c01d809100be0d3450a4091804a00140998b9280bf284404e8bda80a7014c09c805f155d014e0298025000a2e4c056816d1a6a264c6ab898e80a700ec0078053004a00145c9812b01d2262c09c812e807704640af8091004a00145c980f1087e0ca40ba803b014e04cc53b40a787b23d8400e80a7157100ee0128055007604cc5f74175804a01542bb83ff01462a1c01d8a888123057c0128005172604cc078817501222f9c1ff834d14fd05d601280051726009409980f1011205d20afc025000a2e4c0af813300be03c40b6817582ea0ffc5f3417593b604e458d415f80be00940028b93023205b40af80ad1a6a355c4c9415f804a00145c980550272057c58f80f500762cf2051cf5b07b23d846a681652576102c0514119823200940028b93087e014c07a808913da057c4a841198c2604fc14885811c2610fc0298025000a2e4c02a82ff02e204cc0788089023234d40b981d302b60904077825701b207d40e581f311920bb4332800102be26520b9c42b17cd05be012800502e207340e7820d040204d497540f98b12097c34480f8816b07e404280b482db0224012416b8c3e049a0b4c6c505a61d4479a40fb825a042a05dc0bb1b3500960128ba4813741c40e54053813616040294001800203ea03bc00100ed006e000801a801700040054073800201ca03ac00100e9059e0008e8282cb00042fd41638002069a0b0c0010489025e000809682bf0004361415d80020cfa0a8c001076103e600080f8829f00041b6414d800208220a5c001079501b6000806c8257000409541278002049a0a2c00102bd) (ReplayFast.packedGroup 5 0x5a007c55b07a202c2003c613027e000417f827f0af600640128171059a022c002800f268e00542ca80070042046c01b80dd00d607142f585f7025a0c3424f846b053d001e01281710002022c04c802502e20b3400083d1003a0edc1da8013000e01aa00ac613027e15ec04b807300d60f440e285ea801300940b8800101160054017808700120092017c00b004a01540008305002f00940b88001011602b404a80171a561e3c052401d804a01542ad85570aba44a41e88503076e03441e4842f0669006600c83d127110066012817101663ea42f085ff0135005601280550002002c18281710116001400a8021006e046a00ac019001600040b78297005e072c00a85e1009a0eda00ac001003205bc14b802f039607440128171059a01ac014800b003a0154002813b01c60f4402f855501420e3400a80310ada16d414585b8806303bc0ae8044805f00940b882cd00aa0714100805104260412014c02500aa097403582ef2076083408280e2803b00940b8800101160154002861f01a2457404782b11c2600842ca811b018e18b4186849f200645fc26f825d0b7a40ec0354019804a05c400580050002022c2be8021023600dc1668019004a05c40008573078215a4166800501de095417682011f16005200cc02504ae097400d81f500d5002e0128171059a000402a80050016072c0e681f5052e080417682130032014412a8fff0bd215a40778257003700f46884019804a05c4000808b00aa01c400581cd03960a5c10082ed07c215ec10985e90d9a00640a082410c2606a400d80ad1a6a015c0ac401b8006009402a800102e2022c30981a900e203ac04040198c2606a414b8003004a00140b8822304e600cc08d803f004245bc0a78476801700040128055000605c416681d103b6001c03581cf05ca002c118821d002a15ec03b86cd1f8602c200ac0ad1a6a366c618815680170744017802502e20b34000800700d60b940ed816103a20154038800301de050c2b6856900160094044801a8017009402a8171011600a483f8401080e462c0058fa901c603b42fb873906f2048c71a400b86f606dc08340078002076c012800502e207141009011026a0162000c025000a2e4c0058001000e00540a68018802b00540008003004a2fe45ef8bb71322091c2b181911f4100560008007002a00665fc8bf1155e024c50a40078032001a005c001004a184c0d4800317be002c5f4401b931601a44c24019804a015405c40158006009402a831107b23d840b2801d07720ce48a48320800f000c01280550156012401a4001978e006c01d8025000a2e4c194805502e2006401882cd00a6)) (q (ReplayFast.packedGroup 4 0x1546ba8a9309d643ec007401585d20bb400f828301dd004e0058001000e02fc1748025000600240b8808b00aa004c1dc8d75077a0f6c7ff906f010a0054091801903a2072c83b9093071206dc02d40198176048c23d80ed0e72056c0ab82410316064c07285e1013a0e240324015804a02240064013800e009402a82ff0026005488e934b0a86005e084807a802b009402a801311be072c0e884eb0016000400380bf05d20b94001800902e2022c17f8005081612e400a8d250042047c0148166802b00040038003001202ec04a878f02a62f82009c4eb03ea002c0008007017e0ba4172802502e2022c02a82ff005a003c014806e801f000400380030012003c0898067195d003e00080070006002404a80670f1e054c658400b8002023c1eb857d00f2000402881d101762fe2004c001000e000c01280550016441c84c8009008d002e00080070016025c05f400b8002001c93d800b01da1ce40128055017e186409f825f001e03bc7d48241050e056c99f81d10ace4002005c02500aa0bfc036861709ee4264021855d093a018c0a5857109be02bc33981db03ca02a406740099f8a100c2be83d705fe3d0c0a39343212a0c7c70c85eb09ae138c0ed9333015219ca001c02502e2022c02a800300960442003c009000215ec005800700f2) (q (ReplayFast.packedGroup 3 0x1c001800905fe02fc005800d00fe45740bd9347008600ac04f800f03a2071400983f9023a005a007c025039601440fa83bd001d004e05d8bff167202543b19181197d003e00d800f165609645dd400f821e03042338d1317fe396c59c400d8016000400380bf05d20bb417280250006002402a82ff02e200342bd861304fe092c0b08077002a165414086cd266602c423b83ed12320192006c00b0002001c05f82e905da00942e380130ad215cc02e812701da1ce400a800d03a202ec0ab81931e35003601280550002001c001800902e2022c0e5805103ea00b41de800d0046003c849805b06a60314013400f804a) (ReplayFast.packedGroup 0 0x6000401280050021000e0208024800300940028b930002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31941 : (runProg 6 (evenMask 217) (s31941,get4 s31941 0) p31941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h69 h74 h77 h85 h89 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6333 u13 13) u55 55) u77 77) u119 119)
  have u80 := (R (R (R (R Z6334 u13 13) u55 55) u77 77) u119 119)
  have u64 := (R (R (R (R Z6335 u13 13) u55 55) u77 77) u119 119)
  have u128 := (R (R (R (R Z6336 u13 13) u55 55) u77 77) u119 119)
  have u10 := (R (R (R (R (R Z7198 u13 13) u55 55) u74 74) u77 77) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31941 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1199 u119 119),Z6930,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2004,(R (R Z7487 u13 13) u77 77),Z2004,Z2004⟩,Z2882⟩,⟨⟨Z291,Z4287,Z291,Z291⟩,⟨(R u96 Z1446 96),(R (R Z7031 u55 55) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z7751,Z2189,Z2189⟩,(R Z3075 u64 64)⟩,⟨⟨Z541,Z4831,Z541,Z541⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7150,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2343 u77 77),Z7834,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3337⟩,⟨⟨(R Z983 u81 81),(R (R Z6779 u13 13) u77 77),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1858,(R (R Z7393 u55 55) u119 119),Z1858,Z1858⟩,(R u113 Z2556 113),Z3679⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4031,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1250,Z6951,Z1250,Z1250⟩,⟨(R u48 Z2044 48),Z7540,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2946⟩,⟨⟨Z316,Z4399,Z316,Z316⟩,⟨(R u32 Z1530 32),(R (R Z7069 u13 13) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2223,Z7771,Z2223,Z2223⟩,Z3108⟩,⟨⟨Z600,Z5095,Z600,Z600⟩,⟨Z1760,(R (R Z7168 u55 55) u119 119),Z1760,Z1760⟩,(R u112 Z2378 112),Z3418⟩,⟨⟨Z1021,Z6810,Z1021,Z1021⟩,⟨Z1880,(R (R Z7417 u13 13) u77 77),Z1880,Z1880⟩,(R (R Z2650 u50 50) u51 51),Z3758⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,⟨Z1307,Z6995,Z1307,Z1307⟩,⟨(R Z2105 u9 9),(R (R Z7601 u55 55) u119 119),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z2991⟩,⟨⟨(R Z378 u16 16),Z4575,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1576 32),Z7089,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2240,(R (R Z7792 u55 55) u119 119),Z2240,Z2240⟩,(R Z3181 u64 64)⟩,⟨⟨Z742,Z5506,Z742,Z742⟩,⟨Z1808,Z7314,Z1808,Z1808⟩,(R u112 Z2430 112),Z3503⟩,⟨⟨Z1040,Z6858,Z1040,Z1040⟩,⟨Z1931,(R (R Z7454 u13 13) u77 77),Z1931,Z1931⟩,(R u49 Z2686 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4207,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1394,(R (R Z7012 u55 55) u119 119),Z1394,Z1394⟩,⟨Z2144,Z7735,Z2144,Z2144⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R u65 Z447 65),Z4659,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z7131,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u112 Z2281 112),(R (R Z7812 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3250⟩,⟨⟨Z922,Z6729,Z922,Z922⟩,⟨Z1830,Z7371,Z1830,Z1830⟩,(R u49 Z2500 49),Z3647⟩,⟨⟨(R u85 Z1128 85),(R (R Z6880 u55 55) u119 119),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1962,(R (R Z7471 u13 13) u77 77),Z1962,Z1962⟩,Z2776,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1219 32),(R (R Z6936 u13 13) u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,(R (R Z7497 u55 55) u119 119),Z2016,Z2016⟩,(R (R Z2891 u119 119) u128 128)⟩,⟨⟨(R Z295 u69 69),Z4307,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1456 96),Z7036,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z7756,Z2203,Z2203⟩,Z3087⟩,⟨⟨Z559,Z4906,Z559,Z559⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7154 u55 55) u119 119),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z2347 u77 77),(R (R Z7850 u55 55) u119 119),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3357⟩,⟨⟨(R Z988 u81 81),(R (R Z6785 u13 13) u77 77),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1864,(R (R Z7402 u13 13) u77 77),Z1864,Z1864⟩,(R u113 Z2603 113),Z3699⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u89 Z1286 89),Z6961,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2058 112),Z7544,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2965⟩,⟨⟨Z334,Z4415,Z334,Z334⟩,⟨(R u32 Z1534 32),(R (R Z7075 u13 13) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,Z7775,Z2228,Z2228⟩,(R Z3131 u57 57)⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z5240,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1765,(R (R Z7294 u13 13) u77 77),Z1765,Z1765⟩,(R u112 Z2388 112),Z3427⟩,⟨⟨Z1025,Z6839,Z1025,Z1025⟩,⟨Z1891,(R (R Z7421 u13 13) u77 77),Z1891,Z1891⟩,Z2662,Z3762⟩⟩,⟨⟨⟨Z179,Z4123,Z179,Z179⟩,⟨(R u89 Z1335 89),Z6999,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2110,(R (R Z7608 u55 55) u119 119),Z2110,Z2110⟩,Z2995⟩,⟨⟨Z385,Z4593,Z385,Z385⟩,⟨(R u32 Z1580 32),Z7093,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2247 48),Z7798,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3190⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5636,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1812,Z7353,Z1812,Z1812⟩,(R u112 Z2434 112),Z3613⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6862,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1945,(R (R Z7458 u13 13) u77 77),Z1945,Z1945⟩,Z2742,Z3823⟩⟩,⟨⟨⟨Z255,Z4227,Z255,Z255⟩,⟨(R u89 Z1400 89),Z7017,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2164,Z7739,Z2164,Z2164⟩,Z3042⟩,⟨⟨(R u10 Z475 10),Z4673,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1648 96),Z7137,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2292,Z7817,Z2292,Z2292⟩,Z3317⟩,⟨⟨(R Z931 u81 81),Z6740,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1843,Z7375,Z1843,Z1843⟩,(R u113 Z2508 113),Z3656⟩,⟨⟨Z1133,Z6896,Z1133,Z1133⟩,⟨Z1969,(R (R (R (R Z7475 u13 13) u55 55) u77 77) u119 119),Z1969,Z1969⟩,(R Z2782 u117 117),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1235 96),(R (R Z6940 u13 13) u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2025,Z7525,Z2025,Z2025⟩,(R u113 Z2927 113)⟩,⟨⟨Z300,Z4339,Z300,Z300⟩,⟨(R u89 (R u85 Z1497 85) 89),Z7060,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2208,Z7761,Z2208,Z2208⟩,Z3094⟩,⟨⟨Z563,Z4940,Z563,Z563⟩,⟨Z1751,Z7160,Z1751,Z1751⟩,(R u48 Z2359 48),Z3380⟩,⟨⟨Z992,(R (R (R (R Z6789 u13 13) u55 55) u77 77) u119 119),Z992,Z992⟩,⟨Z1868,(R (R Z7406 u13 13) u77 77),Z1868,Z1868⟩,(R u113 Z2616 113),Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u89 Z1293 89),Z6966,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2067 112),(R (R Z7553 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R Z347 u69 69),Z4475,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z7079 u13 13) u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2232,Z7779,Z2232,Z2232⟩,(R Z3152 u117 117)⟩,⟨⟨(R u10 Z688 10),Z5405,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7300 u13 13) u77 77),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u48 Z2403 48),Z3489⟩,⟨⟨Z1030,Z6843,Z1030,Z1030⟩,⟨Z1897,(R (R Z7446 u13 13) u77 77),Z1897,Z1897⟩,Z2673,Z3767⟩⟩,⟨⟨⟨Z187,Z4151,Z187,Z187⟩,⟨(R u89 Z1342 89),Z7003,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2121,(R (R Z7619 u55 55) u119 119),Z2121,Z2121⟩,Z2999⟩,⟨⟨Z392,Z4623,Z392,Z392⟩,⟨(R u96 Z1601 96),Z7100,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2261 48),Z7802,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6716 u13 13) u77 77),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1817,(R (R Z7358 u55 55) u119 119),Z1817,Z1817⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3632⟩,⟨⟨Z1095,Z6866,Z1095,Z1095⟩,⟨Z1953,(R (R Z7462 u13 13) u77 77),Z1953,Z1953⟩,Z2749,Z3831⟩⟩,⟨⟨⟨Z263,Z4247,Z263,Z263⟩,⟨Z1406,Z7021,Z1406,Z1406⟩,⟨Z2170,Z7743,Z2170,Z2170⟩,Z3047⟩,⟨⟨Z512,Z4703,Z512,Z512⟩,⟨Z1659,(R (R Z7141 u55 55) u119 119),Z1659,Z1659⟩,⟨Z2326,Z7822,Z2326,Z2326⟩,Z3321⟩,⟨⟨Z936,Z6745,Z936,Z936⟩,⟨Z1848,(R (R Z7379 u55 55) u119 119),Z1848,Z1848⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3665⟩,⟨⟨Z1140,Z6922,Z1140,Z1140⟩,⟨Z1973,(R (R (R (R Z7479 u13 13) u55 55) u77 77) u119 119),Z1973,Z1973⟩,Z2840,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1242 96),(R (R Z6944 u13 13) u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z7532,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z309,Z4363,Z309,Z309⟩,⟨(R u89 Z1505 89),Z7065,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2212,(R (R Z7765 u55 55) u119 119),Z2212,Z2212⟩,(R Z3103 u128 128)⟩,⟨⟨(R u10 Z569 10),Z4959,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1755,Z7164,Z1755,Z1755⟩,(R u48 Z2364 48),Z3397⟩,⟨⟨Z1016,Z6796,Z1016,Z1016⟩,⟨Z1873,(R (R Z7410 u13 13) u77 77),Z1873,Z1873⟩,Z2645,Z3724⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6970,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2074 112),Z7591,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2986⟩,⟨⟨(R Z352 u69 69),Z4559,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1558 96),Z7085,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,Z7786,Z2236,Z2236⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),Z5441,(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨Z1798,(R (R Z7304 u13 13) u77 77),Z1798,Z1798⟩,(R u48 Z2409 48),Z3496⟩,⟨⟨Z1036,Z6848,Z1036,Z1036⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7450 u13 13) u77 77),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2677,Z3774⟩⟩,⟨⟨⟨Z191,Z4179,Z191,Z191⟩,⟨Z1380,Z7007,Z1380,Z1380⟩,⟨Z2133,(R (R Z7629 u55 55) u119 119),Z2133,Z2133⟩,Z3018⟩,⟨⟨(R Z403 u80 80),Z4643,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1605 96),Z7104,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2274 112),Z7806,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z6723,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1821,Z7362,Z1821,Z1821⟩,(R u112 Z2477 112),Z3639⟩,⟨⟨(R u85 Z1124 85),(R (R Z6874 u55 55) u119 119),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1957,(R (R Z7466 u13 13) u77 77),Z1957,Z1957⟩,(R Z2756 u50 50),Z3847⟩⟩,⟨⟨⟨Z286,Z4267,Z286,Z286⟩,⟨(R u32 Z1432 32),Z7025,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2185 u74 74),Z7747,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3051⟩,⟨⟨Z531,Z4723,Z531,Z531⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7146,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2333,(R (R Z7828 u55 55) u119 119),Z2333,Z2333⟩,Z3326⟩,⟨⟨Z967,Z6771,Z967,Z967⟩,⟨Z1853,Z7385,Z1853,Z1853⟩,(R u113 Z2552 113),Z3672⟩,⟨⟨(R u85 Z1177 85),Z6926,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1977,(R (R (R (R Z7483 u13 13) u55 55) u77 77) u119 119),Z1977,Z1977⟩,(R (R Z2865 u55 55) u64 64),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1203 32),Z6931,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,(R (R Z7488 u13 13) u77 77),Z2007,Z2007⟩,(R (R Z2887 u119 119) u128 128)⟩,⟨⟨Z292,Z4299,Z292,Z292⟩,⟨(R u96 Z1450 96),(R (R Z7032 u55 55) u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2193,Z7753,Z2193,Z2193⟩,(R Z3077 u64 64)⟩,⟨⟨Z542,Z4861,Z542,Z542⟩,⟨Z1712,Z7151,Z1712,Z1712⟩,⟨(R Z2344 u77 77),(R (R Z7838 u55 55) u119 119),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3339⟩,⟨⟨(R Z984 u81 81),(R (R Z6780 u13 13) u77 77),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1859,(R (R Z7394 u55 55) u119 119),Z1859,Z1859⟩,(R u113 Z2557 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4035,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u89 Z1281 89),Z6952,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z7541,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2958⟩,⟨⟨Z320,Z4403,Z320,Z320⟩,⟨(R u32 Z1531 32),(R (R Z7072 u13 13) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2224,(R (R Z7772 u55 55) u119 119),Z2224,Z2224⟩,Z3113⟩,⟨⟨Z611,Z5196,Z611,Z611⟩,⟨Z1761,(R (R Z7169 u55 55) u119 119),Z1761,Z1761⟩,(R u112 Z2385 112),Z3420⟩,⟨⟨Z1022,Z6811,Z1022,Z1022⟩,⟨Z1881,(R (R Z7418 u13 13) u77 77),Z1881,Z1881⟩,(R (R Z2651 u50 50) u51 51),Z3759⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4111,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1322,Z6996,Z1322,Z1322⟩,⟨(R (R Z2107 u9 9) u57 57),Z7605,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2992⟩,⟨⟨Z380,Z4579,Z380,Z380⟩,⟨(R u32 Z1577 32),Z7090,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2241,(R (R Z7793 u55 55) u119 119),Z2241,Z2241⟩,(R Z3182 u64 64)⟩,⟨⟨Z767,Z5591,Z767,Z767⟩,⟨Z1809,(R (R Z7316 u55 55) u119 119),Z1809,Z1809⟩,(R u112 Z2431 112),Z3505⟩,⟨⟨Z1041,(R (R Z6859 u55 55) u119 119),Z1041,Z1041⟩,⟨Z1934,(R (R Z7455 u13 13) u77 77),Z1934,Z1934⟩,(R u49 Z2687 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4215,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 Z1397 89),Z7013,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u10 Z2145 10),Z7736,(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3028⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4663,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1643 96),Z7132,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2285 112),(R (R Z7813 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨Z926,Z6732,Z926,Z926⟩,⟨Z1834,Z7372,Z1834,Z1834⟩,(R u49 Z2501 49),Z3649⟩,⟨⟨(R u85 Z1129 85),Z6883,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1963,(R (R Z7472 u13 13) u77 77),Z1963,Z1963⟩,Z2779,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1221 32),(R (R Z6937 u13 13) u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z7498,Z2018,Z2018⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z296 u69 69),Z4323,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z7053 u13 13) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z7757,Z2204,Z2204⟩,Z3088⟩,⟨⟨Z560,Z4916,Z560,Z560⟩,⟨(R (R Z1737 u2 2) u50 50),Z7155,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2348,(R (R Z7851 u55 55) u119 119),Z2348,Z2348⟩,Z3359⟩,⟨⟨Z989,(R (R Z6786 u13 13) u77 77),Z989,Z989⟩,⟨Z1865,(R (R Z7403 u13 13) u77 77),Z1865,Z1865⟩,(R u113 Z2604 113),Z3701⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u89 Z1287 89),Z6962,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2061 112),Z7545,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z335,Z4419,Z335,Z335⟩,⟨(R u32 Z1535 32),(R (R Z7076 u13 13) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,Z7776,Z2229,Z2229⟩,Z3138⟩,⟨⟨(R Z616 u80 80),Z5353,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1770,(R (R Z7297 u13 13) u77 77),Z1770,Z1770⟩,(R u112 Z2389 112),Z3430⟩,⟨⟨Z1027,Z6840,Z1027,Z1027⟩,⟨Z1892,(R (R Z7422 u13 13) u77 77),Z1892,Z1892⟩,Z2663,Z3763⟩⟩,⟨⟨⟨Z180,Z4127,Z180,Z180⟩,⟨(R u89 Z1337 89),Z7000,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2112,Z7610,Z2112,Z2112⟩,Z2996⟩,⟨⟨Z386,Z4607,Z386,Z386⟩,⟨(R u32 Z1582 32),Z7094,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2253 48),(R (R Z7799 u55 55) u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3194⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5678,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1813,Z7354,Z1813,Z1813⟩,(R u112 Z2435 112),Z3617⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6863,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1946,(R (R Z7459 u13 13) u77 77),Z1946,Z1946⟩,Z2743,Z3828⟩⟩,⟨⟨⟨Z257,Z4231,Z257,Z257⟩,⟨(R u89 Z1401 89),(R (R Z7018 u55 55) u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2165,Z7740,Z2165,Z2165⟩,Z3043⟩,⟨⟨(R u10 Z478 10),Z4683,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1649 96),Z7138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2295,Z7818,Z2295,Z2295⟩,Z3318⟩,⟨⟨(R Z932 u81 81),Z6742,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1845,Z7376,Z1845,Z1845⟩,(R u113 Z2509 113),Z3660⟩,⟨⟨Z1134,(R (R Z6897 u55 55) u119 119),Z1134,Z1134⟩,⟨Z1970,(R (R Z7476 u13 13) u77 77),Z1970,Z1970⟩,(R Z2783 u117 117),Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3999,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u96 Z1236 96),(R (R Z6941 u13 13) u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u119 119),(R (R Z7527 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z303,Z4343,Z303,Z303⟩,⟨(R u89 Z1499 89),Z7062,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2209,Z7762,Z2209,Z2209⟩,Z3098⟩,⟨⟨Z564,Z4946,Z564,Z564⟩,⟨Z1752,Z7161,Z1752,Z1752⟩,(R u48 Z2360 48),Z3384⟩,⟨⟨Z993,(R (R Z6790 u13 13) u77 77),Z993,Z993⟩,⟨Z1869,(R (R (R (R Z7407 u13 13) u55 55) u77 77) u119 119),Z1869,Z1869⟩,(R u113 Z2617 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u89 Z1296 89),(R (R Z6967 u55 55) u119 119),(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u112 Z2070 112),(R (R Z7557 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2976⟩,⟨⟨(R Z348 u69 69),Z4483,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7080 u13 13) u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2233,Z7781,Z2233,Z2233⟩,(R Z3153 u117 117)⟩,⟨⟨(R u10 Z689 10),Z5409,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7301 u13 13) u77 77),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u48 Z2404 48),Z3491⟩,⟨⟨Z1031,(R (R Z6844 u55 55) u119 119),Z1031,Z1031⟩,⟨Z1899,(R (R Z7447 u13 13) u77 77),Z1899,Z1899⟩,Z2674,Z3769⟩⟩,⟨⟨⟨Z188,Z4159,Z188,Z188⟩,⟨Z1348,Z7004,Z1348,Z1348⟩,⟨Z2122,Z7621,Z2122,Z2122⟩,Z3005⟩,⟨⟨Z398,Z4627,Z398,Z398⟩,⟨(R u96 Z1602 96),Z7101,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2266,Z7803,Z2266,Z2266⟩,(R Z3207 u128 128)⟩,⟨⟨Z883,Z6718,Z883,Z883⟩,⟨Z1818,Z7359,Z1818,Z1818⟩,(R u112 Z2472 112),Z3633⟩,⟨⟨Z1114,Z6867,Z1114,Z1114⟩,⟨Z1954,(R (R Z7463 u13 13) u77 77),Z1954,Z1954⟩,Z2750,Z3832⟩⟩,⟨⟨⟨Z267,Z4251,Z267,Z267⟩,⟨Z1411,Z7022,Z1411,Z1411⟩,⟨Z2176,(R (R Z7744 u55 55) u119 119),Z2176,Z2176⟩,Z3048⟩,⟨⟨Z518,Z4711,Z518,Z518⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2327,(R (R Z7823 u55 55) u119 119),Z2327,Z2327⟩,Z3322⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6746,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1850,Z7380,Z1850,Z1850⟩,(R u113 Z2549 113),Z3668⟩,⟨⟨Z1147,Z6923,Z1147,Z1147⟩,⟨Z1974,(R (R Z7480 u13 13) u77 77),Z1974,Z1974⟩,Z2852,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1244 96),(R (R Z6945 u13 13) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z7533,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2936 113)⟩,⟨⟨Z310,Z4383,Z310,Z310⟩,⟨(R u85 Z1507 85),Z7066,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2217,Z7768,Z2217,Z2217⟩,(R Z3104 u128 128)⟩,⟨⟨(R u10 Z580 10),Z5014,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1756,Z7165,Z1756,Z1756⟩,(R u112 Z2375 112),Z3399⟩,⟨⟨Z1017,Z6798,Z1017,Z1017⟩,⟨Z1874,(R (R Z7413 u13 13) u77 77),Z1874,Z1874⟩,Z2646,Z3730⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,⟨(R u89 (R Z1304 u81 81) 89),Z6992,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u112 Z2076 112),(R (R Z7593 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2987⟩,⟨⟨Z353,Z4563,Z353,Z353⟩,⟨(R u96 Z1559 96),Z7086,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2237,(R (R Z7787 u55 55) u119 119),Z2237,Z2237⟩,Z3158⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5491,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1799,(R (R Z7305 u13 13) u77 77),Z1799,Z1799⟩,(R u48 Z2411 48),Z3498⟩,⟨⟨Z1037,(R (R Z6852 u55 55) u119 119),Z1037,Z1037⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7451 u13 13) u77 77),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2678,Z3793⟩⟩,⟨⟨⟨Z192,Z4183,Z192,Z192⟩,⟨(R u89 Z1388 89),Z7009,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2134,Z7630,Z2134,Z2134⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z404 u80 80),Z4647,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1606 96),Z7106,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2275 112),Z7807,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3224⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6724,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1822,(R (R Z7366 u55 55) u119 119),Z1822,Z1822⟩,(R u112 Z2478 112),Z3641⟩,⟨⟨(R u85 Z1125 85),Z6876,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1958,(R (R Z7468 u13 13) u77 77),Z1958,Z1958⟩,(R Z2757 u50 50),Z3848⟩⟩,⟨⟨⟨Z288,Z4275,Z288,Z288⟩,⟨(R u96 Z1440 96),(R (R Z7027 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2186 u74 74),Z7748,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3052⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4727,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7147,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2335,(R (R Z7829 u55 55) u119 119),Z2335,Z2335⟩,Z3327⟩,⟨⟨Z968,Z6773,Z968,Z968⟩,⟨Z1854,(R (R Z7388 u55 55) u119 119),Z1854,Z1854⟩,(R u113 Z2553 113),Z3674⟩,⟨⟨(R u85 Z1185 85),Z6927,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1988,(R (R (R (R Z7484 u13 13) u55 55) u77 77) u119 119),Z1988,Z1988⟩,(R Z2866 u64 64),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3885,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1216 32),(R (R Z6932 u13 13) u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z7491,Z2010,Z2010⟩,(R (R Z2888 u119 119) u128 128)⟩,⟨⟨Z293,Z4301,Z293,Z293⟩,⟨(R u96 Z1451 96),(R (R Z7033 u55 55) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2198,Z7754,Z2198,Z2198⟩,Z3080⟩,⟨⟨Z551,Z4892,Z551,Z551⟩,⟨(R Z1734 u2 2),Z7152,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R Z2345 u77 77),Z7840,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3351⟩,⟨⟨(R Z985 u81 81),(R (R Z6783 u13 13) u77 77),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1860,(R (R Z7398 u13 13) u77 77),Z1860,Z1860⟩,(R u113 Z2558 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u89 Z1283 89),(R (R Z6955 u55 55) u119 119),(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u48 Z2048 48),(R (R Z7542 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2959⟩,⟨⟨(R Z323 u3 3),Z4407,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1532 32),(R (R Z7073 u13 13) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z7773,Z2226,Z2226⟩,(R Z3126 u57 57)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5201,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1762,Z7171,Z1762,Z1762⟩,(R u112 Z2386 112),Z3422⟩,⟨⟨Z1023,(R (R Z6814 u55 55) u119 119),Z1023,Z1023⟩,⟨Z1886,(R (R (R (R Z7419 u13 13) u55 55) u77 77) u119 119),Z1886,Z1886⟩,(R (R Z2652 u50 50) u51 51),Z3760⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4115,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u10 Z1323 10),(R (R Z6997 u55 55) u119 119),(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7606,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2993⟩,⟨⟨Z382,Z4583,Z382,Z382⟩,⟨(R u32 Z1578 32),(R (R Z7091 u55 55) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2242,Z7796,Z2242,Z2242⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5618,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1810,Z7325,Z1810,Z1810⟩,(R u112 Z2432 112),Z3506⟩,⟨⟨(R u85 Z1070 85),Z6860,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1941,(R (R Z7456 u13 13) u77 77),Z1941,Z1941⟩,(R u49 Z2698 49),Z3810⟩⟩,⟨⟨⟨(R (R Z218 u13 13) u21 21),Z4223,(R (R Z218 u13 13) u21 21),(R (R Z218 u13 13) u21 21)⟩,⟨(R u89 Z1398 89),Z7014,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u10 Z2146 10),(R (R Z7737 u55 55) u119 119),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3034⟩,⟨⟨(R u10 Z471 10),Z4667,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1644 96),(R (R Z7133 u55 55) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2286 112),(R (R Z7814 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z927,(R (R Z6733 u13 13) u77 77),Z927,Z927⟩,⟨Z1839,(R (R Z7373 u55 55) u119 119),Z1839,Z1839⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3651⟩,⟨⟨(R u85 Z1130 85),(R (R Z6886 u13 13) u77 77),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1967,(R (R Z7473 u13 13) u77 77),Z1967,Z1967⟩,Z2780,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3987,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1229 96),(R (R Z6938 u13 13) u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z7499,Z2021,Z2021⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z297 u69 69),Z4331,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1458 96),Z7054,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R (R Z7759 u55 55) u119 119),Z2205,Z2205⟩,Z3092⟩,⟨⟨Z561,Z4921,Z561,Z561⟩,⟨Z1749,Z7157,Z1749,Z1749⟩,(R u48 Z2350 48),Z3368⟩,⟨⟨Z990,(R (R Z6787 u13 13) u77 77),Z990,Z990⟩,⟨Z1866,(R (R Z7404 u13 13) u77 77),Z1866,Z1866⟩,(R u113 Z2605 113),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u89 Z1290 89),Z6963,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2064 112),Z7546,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z336,Z4459,Z336,Z336⟩,⟨(R u96 Z1546 96),(R (R Z7077 u13 13) u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2230,Z7777,Z2230,Z2230⟩,Z3141⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5357,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨(R Z1787 u3 3),(R (R Z7298 u13 13) u77 77),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u112 Z2390 112),Z3439⟩,⟨⟨Z1028,Z6841,Z1028,Z1028⟩,⟨Z1894,(R (R Z7444 u13 13) u77 77),Z1894,Z1894⟩,Z2668,Z3764⟩⟩,⟨⟨⟨Z182,Z4131,Z182,Z182⟩,⟨(R u89 Z1338 89),Z7001,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2113,Z7611,Z2113,Z2113⟩,Z2997⟩,⟨⟨Z389,Z4611,Z389,Z389⟩,⟨(R u96 Z1599 96),Z7098,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2259 48),Z7800,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3201⟩,⟨⟨(R Z775 u80 80),Z5679,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1814,Z7355,Z1814,Z1814⟩,(R u112 Z2436 112),Z3619⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6864,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1948,(R (R Z7460 u13 13) u77 77),Z1948,Z1948⟩,Z2744,Z3829⟩⟩,⟨⟨⟨Z261,Z4239,Z261,Z261⟩,⟨(R u89 Z1402 89),Z7019,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2167,Z7741,Z2167,Z2167⟩,Z3044⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4691,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1652 96),Z7139,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2312,(R (R Z7819 u55 55) u119 119),Z2312,Z2312⟩,Z3319⟩,⟨⟨(R Z933 u81 81),Z6743,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1846,Z7377,Z1846,Z1846⟩,(R u113 Z2512 113),Z3661⟩,⟨⟨Z1138,(R (R Z6917 u13 13) u77 77),Z1138,Z1138⟩,⟨Z1971,(R (R Z7477 u13 13) u77 77),Z1971,Z1971⟩,(R Z2784 u117 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1238 96),(R (R (R (R Z6942 u13 13) u55 55) u77 77) u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u119 119),Z7528,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u113 Z2930 113)⟩,⟨⟨Z304,Z4355,Z304,Z304⟩,⟨(R u85 Z1501 85),Z7063,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2210,(R (R Z7763 u55 55) u119 119),Z2210,Z2210⟩,(R Z3099 u128 128)⟩,⟨⟨Z565,Z4947,Z565,Z565⟩,⟨Z1753,Z7162,Z1753,Z1753⟩,(R u48 Z2362 48),Z3385⟩,⟨⟨Z999,(R (R Z6791 u13 13) u77 77),Z999,Z999⟩,⟨Z1870,(R (R Z7408 u13 13) u77 77),Z1870,Z1870⟩,(R Z2626 u119 119),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 Z1299 89),Z6968,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u112 Z2071 112),Z7589,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2978⟩,⟨⟨(R Z349 u69 69),Z4499,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z7081 u13 13) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2234,Z7782,Z2234,Z2234⟩,(R Z3155 u117 117)⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),Z5436,(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,⟨Z1796,(R (R Z7302 u13 13) u77 77),Z1796,Z1796⟩,(R u48 Z2406 48),Z3493⟩,⟨⟨Z1034,Z6845,Z1034,Z1034⟩,⟨(R Z1919 u69 69),(R (R Z7448 u13 13) u77 77),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2675,Z3771⟩⟩,⟨⟨⟨Z189,Z4161,Z189,Z189⟩,⟨(R Z1359 u74 74),(R (R Z7005 u55 55) u119 119),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2130,(R (R Z7623 u55 55) u119 119),Z2130,Z2130⟩,Z3006⟩,⟨⟨(R Z400 u80 80),Z4635,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1603 96),Z7102,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2269 112),(R (R Z7804 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z905 u50 50),Z6721,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1819,Z7360,Z1819,Z1819⟩,(R u112 Z2473 112),Z3635⟩,⟨⟨(R Z1119 u21 21),Z6868,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1955,(R (R (R (R Z7464 u13 13) u55 55) u77 77) u119 119),Z1955,Z1955⟩,Z2754,Z3842⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4255,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1414 32),(R (R Z7023 u55 55) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2179,Z7745,Z2179,Z2179⟩,Z3049⟩,⟨⟨Z519,Z4715,Z519,Z519⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7144,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2329,Z7824,Z2329,Z2329⟩,Z3323⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6764 u13 13) u77 77),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1851,Z7381,Z1851,Z1851⟩,(R u113 Z2550 113),Z3670⟩,⟨⟨Z1148,Z6924,Z1148,Z1148⟩,⟨Z1975,(R (R Z7481 u13 13) u77 77),Z1975,Z1975⟩,Z2853,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1245 96),Z6949,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R (R Z7535 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z314,Z4387,Z314,Z314⟩,⟨(R u89 (R u85 Z1510 85) 89),Z7067,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2218,Z7769,Z2218,Z2218⟩,Z3105⟩,⟨⟨(R Z590 u16 16),Z5015,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1757,Z7166,Z1757,Z1757⟩,(R u112 Z2376 112),Z3412⟩,⟨⟨Z1018,Z6801,Z1018,Z1018⟩,⟨Z1875,(R (R Z7414 u13 13) u77 77),Z1875,Z1875⟩,Z2647,Z3733⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,⟨(R u89 (R Z1305 u81 81) 89),Z6993,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2079,Z7595,Z2079,Z2079⟩,Z2988⟩,⟨⟨Z354,Z4567,Z354,Z354⟩,⟨(R u96 Z1560 96),Z7087,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2238,Z7789,Z2238,Z2238⟩,Z3163⟩,⟨⟨Z724,Z5492,Z724,Z724⟩,⟨Z1800,(R (R Z7306 u13 13) u77 77),Z1800,Z1800⟩,(R u112 Z2428 112),Z3500⟩,⟨⟨Z1038,Z6856,Z1038,Z1038⟩,⟨Z1924,(R (R Z7452 u13 13) u77 77),Z1924,Z1924⟩,Z2679,Z3794⟩⟩,⟨⟨⟨Z193,Z4191,Z193,Z193⟩,⟨(R u89 Z1389 89),Z7010,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2135,Z7733,Z2135,Z2135⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R Z405 u80 80),Z4649,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1607 96),Z7128,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2279 112),(R (R Z7808 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨Z920,Z6726,Z920,Z920⟩,⟨Z1824,Z7369,Z1824,Z1824⟩,(R u112 Z2481 112),Z3642⟩,⟨⟨(R u85 Z1126 85),(R (R Z6878 u55 55) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1959,(R (R Z7469 u13 13) u77 77),Z1959,Z1959⟩,(R Z2759 u50 50),Z3849⟩⟩,⟨⟨⟨Z289,Z4279,Z289,Z289⟩,⟨(R u96 Z1444 96),Z7028,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2187 u74 74),Z7749,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3054⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4731,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7148 u55 55) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,Z7830,Z2338,Z2338⟩,Z3328⟩,⟨⟨Z971,Z6774,Z971,Z971⟩,⟨Z1856,Z7390,Z1856,Z1856⟩,(R u113 Z2554 113),Z3675⟩,⟨⟨(R u85 Z1186 85),(R (R Z6928 u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1990,(R (R (R (R Z7485 u13 13) u55 55) u77 77) u119 119),Z1990,Z1990⟩,Z2878,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3975,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1218 32),(R (R Z6933 u13 13) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z7493,Z2014,Z2014⟩,(R (R Z2890 u119 119) u128 128)⟩,⟨⟨(R Z294 u69 69),Z4303,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1452 96),Z7034,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2199,(R (R Z7755 u55 55) u119 119),Z2199,Z2199⟩,Z3086⟩,⟨⟨Z557,Z4905,Z557,Z557⟩,⟨(R (R Z1735 u2 2) u50 50),Z7153,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2346 u77 77),(R (R Z7845 u55 55) u119 119),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3352⟩,⟨⟨(R Z986 u81 81),(R (R Z6784 u13 13) u77 77),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1863,(R (R Z7401 u13 13) u77 77),Z1863,Z1863⟩,Z2574,Z3697⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u89 Z1284 89),Z6956,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2050 48),Z7543,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2962⟩,⟨⟨Z333,Z4411,Z333,Z333⟩,⟨(R u32 Z1533 32),(R (R Z7074 u13 13) u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z7774,Z2227,Z2227⟩,(R Z3130 u57 57)⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5202,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1763,(R (R Z7293 u13 13) u77 77),Z1763,Z1763⟩,(R u112 Z2387 112),Z3424⟩,⟨⟨Z1024,Z6816,Z1024,Z1024⟩,⟨Z1887,(R (R Z7420 u13 13) u77 77),Z1887,Z1887⟩,Z2661,Z3761⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4119,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u10 Z1327 10),Z6998,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7607,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2994⟩,⟨⟨Z383,Z4587,Z383,Z383⟩,⟨(R u32 Z1579 32),Z7092,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2243 48),Z7797,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3189⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5634,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1811,(R (R Z7328 u55 55) u119 119),Z1811,Z1811⟩,(R u112 Z2433 112),Z3534⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6861,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1943,(R (R (R (R Z7457 u13 13) u55 55) u77 77) u119 119),Z1943,Z1943⟩,Z2734,Z3813⟩⟩,⟨⟨⟨Z247,Z4225,Z247,Z247⟩,⟨(R u89 Z1399 89),Z7016,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u10 Z2156 10),Z7738,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3035⟩,⟨⟨(R u10 Z472 10),Z4671,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1645 96),Z7134,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2287 112),Z7815,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R Z3262 u119 119) u128 128)⟩,⟨⟨(R Z930 u81 81),Z6734,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1840,Z7374,Z1840,Z1840⟩,(R u113 Z2506 113),Z3654⟩,⟨⟨(R u85 Z1131 85),Z6891,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1968,(R (R Z7474 u13 13) u77 77),Z1968,Z1968⟩,(R Z2781 u117 117),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1232 96),(R (R Z6939 u13 13) u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2024 u119 119),Z7523,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z298 u69 69),Z4335,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1466,Z7058,Z1466,Z1466⟩,⟨Z2207,Z7760,Z2207,Z2207⟩,Z3093⟩,⟨⟨Z562,Z4932,Z562,Z562⟩,⟨Z1750,(R (R Z7159 u55 55) u119 119),Z1750,Z1750⟩,(R u48 Z2351 48),Z3375⟩,⟨⟨Z991,(R (R Z6788 u13 13) u77 77),Z991,Z991⟩,⟨Z1867,(R (R Z7405 u13 13) u77 77),Z1867,Z1867⟩,(R u113 Z2615 113),Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 Z1292 89),Z6964,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2065 112),(R (R Z7548 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z346,Z4463,Z346,Z346⟩,⟨(R u96 Z1547 96),(R (R (R (R Z7078 u13 13) u55 55) u77 77) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2231,(R (R Z7778 u55 55) u119 119),Z2231,Z2231⟩,Z3147⟩,⟨⟨Z671,Z5403,Z671,Z671⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7299 u13 13) u77 77),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2401,Z3488⟩,⟨⟨Z1029,Z6842,Z1029,Z1029⟩,⟨Z1896,(R (R Z7445 u13 13) u77 77),Z1896,Z1896⟩,Z2669,Z3765⟩⟩,⟨⟨⟨Z186,Z4135,Z186,Z186⟩,⟨(R u89 Z1340 89),Z7002,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2115,(R (R Z7614 u55 55) u119 119),Z2115,Z2115⟩,Z2998⟩,⟨⟨Z391,Z4615,Z391,Z391⟩,⟨(R u96 Z1600 96),Z7099,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2260 48),Z7801,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6715,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z7357,Z1815,Z1815⟩,(R u112 Z2437 112),Z3620⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z6865 u55 55) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1951,(R (R Z7461 u13 13) u77 77),Z1951,Z1951⟩,Z2748,Z3830⟩⟩,⟨⟨⟨Z262,Z4243,Z262,Z262⟩,⟨Z1403,Z7020,Z1403,Z1403⟩,⟨Z2168,Z7742,Z2168,Z2168⟩,Z3046⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4699,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7140,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2317 u13 13),Z7820,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3320⟩,⟨⟨(R Z934 u81 81),(R (R Z6744 u55 55) u119 119),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1847,Z7378,Z1847,Z1847⟩,(R u113 Z2513 113),Z3663⟩,⟨⟨Z1139,Z6919,Z1139,Z1139⟩,⟨Z1972,(R (R Z7478 u13 13) u77 77),Z1972,Z1972⟩,(R Z2785 u117 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1241 96),(R (R Z6943 u13 13) u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,Z7531,Z2030,Z2030⟩,(R u113 Z2933 113)⟩,⟨⟨Z308,Z4359,Z308,Z308⟩,⟨(R u89 (R u85 Z1503 85) 89),(R (R Z7064 u55 55) u119 119),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2211,(R (R Z7764 u55 55) u119 119),Z2211,Z2211⟩,(R Z3101 u128 128)⟩,⟨⟨(R u10 Z567 10),Z4953,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1754,(R (R Z7163 u55 55) u119 119),Z1754,Z1754⟩,(R u48 Z2363 48),Z3394⟩,⟨⟨Z1005,(R (R Z6792 u13 13) u77 77),Z1005,Z1005⟩,⟨Z1871,(R (R Z7409 u13 13) u77 77),Z1871,Z1871⟩,Z2628,Z3721⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,⟨(R u89 (R Z1301 u81 81) 89),Z6969,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u112 Z2073 112),Z7590,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2985⟩,⟨⟨(R Z350 u69 69),Z4555,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1557 96),Z7082,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2235,Z7784,Z2235,Z2235⟩,(R Z3156 u117 117)⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u80 80),Z5440,(R (R (R Z719 u74 74) u77 77) u80 80),(R (R (R Z719 u74 74) u77 77) u80 80)⟩,⟨Z1797,(R (R (R (R Z7303 u13 13) u55 55) u77 77) u119 119),Z1797,Z1797⟩,(R u48 Z2408 48),Z3495⟩,⟨⟨Z1035,Z6846,Z1035,Z1035⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R (R Z7449 u13 13) u55 55) u77 77) u119 119),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2676,Z3773⟩⟩,⟨⟨⟨Z190,Z4175,Z190,Z190⟩,⟨Z1360,Z7006,Z1360,Z1360⟩,⟨Z2131,(R (R Z7627 u55 55) u119 119),Z2131,Z2131⟩,Z3009⟩,⟨⟨(R Z401 u80 80),Z4639,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u96 Z1604 96),(R (R Z7103 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2273 112),Z7805,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z6722,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1820,Z7361,Z1820,Z1820⟩,(R u112 Z2474 112),Z3637⟩,⟨⟨(R u85 Z1122 85),(R (R Z6870 u55 55) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1956,(R (R Z7465 u13 13) u77 77),Z1956,Z1956⟩,(R Z2755 u50 50),Z3845⟩⟩,⟨⟨⟨Z285,Z4259,Z285,Z285⟩,⟨(R u32 Z1431 32),Z7024,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2184 u74 74),Z7746,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3050⟩,⟨⟨Z522,Z4719,Z522,Z522⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7145,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2332,(R (R Z7827 u55 55) u119 119),Z2332,Z2332⟩,Z3325⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6769,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1852,(R (R Z7384 u55 55) u119 119),Z1852,Z1852⟩,(R u113 Z2551 113),Z3671⟩,⟨⟨(R u85 Z1175 85),Z6925,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1976,(R (R Z7482 u13 13) u77 77),Z1976,Z1976⟩,(R (R Z2864 u55 55) u64 64),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1247 96),Z6950,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z7539,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z315,Z4391,Z315,Z315⟩,⟨Z1519,(R (R Z7068 u13 13) u77 77),Z1519,Z1519⟩,⟨Z2219,Z7770,Z2219,Z2219⟩,Z3107⟩,⟨⟨Z599,Z5089,Z599,Z599⟩,⟨Z1759,(R (R Z7167 u55 55) u119 119),Z1759,Z1759⟩,(R u112 Z2377 112),Z3417⟩,⟨⟨Z1019,Z6808,Z1019,Z1019⟩,⟨Z1879,(R (R Z7415 u13 13) u77 77),Z1879,Z1879⟩,Z2648,Z3756⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,⟨(R u89 (R Z1306 u81 81) 89),Z6994,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2083,Z7597,Z2083,Z2083⟩,Z2989⟩,⟨⟨(R Z377 u16 16),Z4571,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1561 96),Z7088,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2239,(R (R Z7791 u55 55) u119 119),Z2239,Z2239⟩,Z3167⟩,⟨⟨Z741,Z5497,Z741,Z741⟩,⟨Z1801,Z7312,Z1801,Z1801⟩,(R u112 Z2429 112),Z3501⟩,⟨⟨Z1039,Z6857,Z1039,Z1039⟩,⟨Z1930,(R (R Z7453 u13 13) u77 77),Z1930,Z1930⟩,Z2680,Z3797⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4199,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1390 89),Z7011,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2136,Z7734,Z2136,Z2136⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4657,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1608 96),Z7130,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2280 112),Z7810,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z921,Z6728,Z921,Z921⟩,⟨Z1828,Z7370,Z1828,Z1828⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3644⟩,⟨⟨(R u85 Z1127 85),(R (R Z6879 u55 55) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1960,(R (R (R (R Z7470 u13 13) u55 55) u77 77) u119 119),Z1960,Z1960⟩,Z2774,Z3850⟩⟩,⟨⟨⟨Z290,Z4283,Z290,Z290⟩,⟨(R u96 Z1445 96),Z7029,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u74 74),(R (R Z7750 u55 55) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3066⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4744,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7149,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2342,(R (R Z7833 u55 55) u119 119),Z2342,Z2342⟩,Z3333⟩,⟨⟨Z980,Z6776,Z980,Z980⟩,⟨Z1857,(R (R Z7392 u55 55) u119 119),Z1857,Z1857⟩,(R u113 Z2555 113),Z3677⟩,⟨⟨(R u85 Z1188 85),Z6929,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1998 u55 55),(R (R Z7486 u13 13) u77 77),(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2879,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31941 ok31941)
