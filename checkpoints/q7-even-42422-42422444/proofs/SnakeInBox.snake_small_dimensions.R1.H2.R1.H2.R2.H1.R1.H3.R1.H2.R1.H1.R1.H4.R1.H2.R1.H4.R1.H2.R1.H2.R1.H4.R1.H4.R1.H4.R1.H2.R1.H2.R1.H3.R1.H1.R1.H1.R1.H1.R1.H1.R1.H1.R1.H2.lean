import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s11424 : Store4 := (node (node (node (node (node (lf 1589386) (lf 5436465169) (lf 3244411) (lf 1108019656671526932)) (node (lf 3959660571) (lf 8523603999) (lf 8855419026968287068190) (lf 111063828348996)) (node (lf 3288719377) (lf 13724918087124272185396) (lf 111061479538738) (lf 3288719377)) (node (lf 1548449) (lf 3424537) (lf 9529868302) (lf 1548449))) (node (node (lf 42334217707533) (lf 119860996235458) (lf 7379409277394614468624) (lf 409636)) (node (lf 52228882915343) (lf 23757471850) (lf 7600959373956556062766) (lf 9224444009022999085138)) (node (lf 1499191) (lf 9445854497302006923448) (lf 74769609424904) (lf 1499191)) (node (lf 1026937276964839618) (lf 3408193) (lf 10334978068) (lf 1026937276964839618))) (node (node (lf 927828394321764490) (lf 14430134471) (lf 6641584554839210524696) (lf 16778215466)) (node (lf 160532187676709) (lf 8255266891) (lf 891801246032773128) (lf 160532187676709)) (node (lf 16711622809) (lf 140754468946108) (lf 9002650696090946486284) (lf 16711622809)) (node (lf 128106595131529) (lf 3244363) (lf 115454224252948) (lf 128106595131529))) (node (node (lf 3556974613) (lf 67626072694859) (lf 9150422815860589019164) (lf 14093533234)) (node (lf 1342130966965354539) (lf 1153054011328954544) (lf 17247322132) (lf 1342130966965354539)) (node (lf 16980091067) (lf 2105585) (lf 78068144308238) (lf 16980091067)) (node (lf 42336231399437) (lf 3260771) (lf 945866977925742612) (lf 42336231399437)))) (node (node (node (lf 1188989886728962057) (lf 14027448521) (lf 3383707) (lf 10335109146)) (node (lf 6107160603) (lf 14967070879) (lf 7822230227550390878248) (lf 9224281872839343685702)) (node (lf 11879653521) (lf 136905641074869) (lf 1044942876494856260) (lf 11879653521)) (node (lf 1614019) (lf 3178789) (lf 111060204470286) (lf 1614019))) (node (node (lf 918820095555379338) (lf 64327403610181) (lf 7379472327789397770256) (lf 115454224252970)) (node (lf 8191210140627843104910) (lf 16443580645) (lf 8043708259921224646714) (lf 137454926381166)) (node (lf 16577454263) (lf 69827377979451) (lf 9126969352) (lf 16577454263)) (node (lf 179226167279687) (lf 3178821) (lf 294932) (lf 179226167279687))) (node (node (lf 82209907429036952849072136) (lf 5973385241) (lf 6862900449926877265948) (lf 1071964470836232242)) (node (lf 1491112) (lf 16040943819) (lf 88520081440780) (lf 1491112)) (node (lf 32439015923739) (lf 115457138711704186097745982) (lf 84671790792716) (lf 32439015923739)) (node (lf 1486246156383649867) (lf 3359063) (lf 135247849472020) (lf 1486246156383649867))) (node (node (lf 117659959279768) (lf 120410684874907) (lf 9150566931048665137180) (lf 1126015363751493682)) (node (lf 12617908397) (lf 7852679219) (lf 115459526115348) (lf 12617908397)) (node (lf 8523341855) (lf 3449251) (lf 945833992576466958) (lf 8523341855)) (node (lf 114362968260748) (lf 3285391) (lf 1126010965704917012) (lf 114362968260748)))) (node (node (node (lf 109962438246537) (lf 5839167571) (lf 5829873768000938803216) (lf 1107970178647736346)) (node (lf 981871590655615114) (lf 106390194915959185433296928) (lf 9150395803058917769260) (lf 130855440597066)) (node (lf 11289920815357227335731) (lf 140204310192311) (lf 1044946175029739594) (lf 11289920815357227335731)) (node (lf 178125984563269) (lf 3326245) (lf 9224281842053018107918) (lf 178125984563269))) (node (node (lf 43432789811215) (lf 134154915848388) (lf 8043618164838932889616) (lf 909834881834975274)) (node (lf 270361) (lf 66527500509225) (lf 9298140900131284402234) (lf 270361)) (node (lf 3825639449) (lf 140204713140459) (lf 945830694041829384) (lf 3825639449)) (node (lf 1646665) (lf 3162439) (lf 115454224187412) (lf 1646665))) (node (node (lf 97316511015049) (lf 14564384969) (lf 9371657643955939688476) (lf 13288128562)) (node (lf 10920940896786848227336) (lf 13503521126143666798638) (lf 909815644810723340) (lf 10920940896786848227336)) (node (lf 138001394393243) (lf 9445881518900173848766) (lf 1107962482066341900) (lf 138001394393243)) (node (lf 8634058124478226456770) (lf 3408225) (lf 13153894420) (lf 8634058124478226456770))) (node (node (lf 10330573028833030774804) (lf 1126021967331803290) (lf 7600896314765679738910) (lf 16375513138)) (node (lf 34637770743823) (lf 8255332435) (lf 134151224066068) (lf 34637770743823)) (node (lf 12819226783) (lf 3178761) (lf 9529753614) (lf 12819226783)) (node (lf 61028197556239) (lf 3178869) (lf 1126015363751493652) (lf 61028197556239)))) (node (node (node (lf 10403045515) (lf 7718264915) (lf 7600761199080276983824) (lf 137449289236506)) (node (lf 51129237069845) (lf 1777825) (lf 9150539918246993887276) (lf 9224471026222716846154)) (node (lf 64324987297813) (lf 139654554370230) (lf 1108000965712068690) (lf 64324987297813)) (node (lf 125908377247941) (lf 3244331) (lf 9224470993237368012814) (lf 125908377247941))) (node (node (lf 1216014783430656015) (lf 119311441748167) (lf 6862891440528599253016) (lf 13556596778)) (node (lf 1319065) (lf 1925227) (lf 725156514947497992) (lf 1319065)) (node (lf 12416639129) (lf 68727732084797) (lf 9224317867551502254088) (lf 12416639129)) (node (lf 57729796874311) (lf 3293511) (lf 137447141097492) (lf 57729796874311))) (node (node (lf 679957) (lf 16711884953) (lf 7600842270470639566876) (lf 1071967769371164722)) (node (lf 15637881001) (lf 13577380161132323012656) (lf 909815644944941070) (lf 15637881001)) (node (lf 4094074909) (lf 1056881) (lf 9076743917160580661260) (lf 4094074909)) (node (lf 8634058124478159274122) (lf 3539297) (lf 13288128532) (lf 8634058124478159274122))) (node (node (lf 1269787) (lf 8389369885) (lf 9297996769550045495326) (lf 1126030756914511922)) (node (lf 12819226767) (lf 68727597867093) (lf 10805788698) (lf 12819226767)) (node (lf 1564861) (lf 3293455) (lf 1071934784022069262) (lf 1564861)) (node (lf 8781650092566125297862) (lf 3473785) (lf 16509747220) (lf 8781650092566125297862))))) (node (node (node (node (lf 1122313) (lf 5436416017) (lf 3391869) (lf 1126034055449444372)) (node (lf 6107144219) (lf 14967070935) (lf 9150566932148176764958) (lf 115461874925636)) (node (lf 3288670225) (lf 139104933028053) (lf 1318962) (lf 3288670225)) (node (lf 1515681) (lf 3490073) (lf 1098956382189010958) (lf 1515681))) (node (node (lf 42334217805837) (lf 119861130453186) (lf 7526983229984559317008) (lf 14093533220)) (node (lf 52231030431771) (lf 1925349) (lf 8043618184630142189620) (lf 9076897078030818508882)) (node (lf 1515703) (lf 9445854496202495295672) (lf 74770146295816) (lf 1515703)) (node (lf 1630279) (lf 3506497) (lf 1098962979258581012) (lf 1630279))) (node (node (lf 927837191354310794) (lf 16577650899) (lf 8043618169236979400728) (lf 909834881834975282)) (node (lf 12282355881) (lf 8255266859) (lf 909815644542287880) (lf 12282355881)) (node (lf 1531963) (lf 140754468896956) (lf 9224011624975863758860) (lf 1531963)) (node (lf 8560262142083443769540) (lf 3293515) (lf 409620) (lf 8560262142083443769540))) (node (node (lf 46731190542357) (lf 67626072629275) (lf 9297996768450533867548) (lf 1071972167417741362)) (node (lf 1342130966965370923) (lf 7986913395) (lf 10804936724) (lf 1342130966965370923)) (node (lf 12684992669) (lf 3252619) (lf 78068681179150) (lf 12684992669)) (node (lf 114912724082885) (lf 3309923) (lf 13556596756) (lf 114912724082885)))) (node (node (node (lf 92919001391241) (lf 14027432137) (lf 3506559) (lf 10335174682)) (node (lf 50031738740763) (lf 14967038159) (lf 8043618178033072422952) (lf 115462009143366)) (node (lf 7717953587) (lf 2023543) (lf 909835987185123398) (lf 7717953587)) (node (lf 1630403) (lf 3195173) (lf 8781559984283183562766) (lf 1630403))) (node (node (lf 918828891648401546) (lf 102762089264516544363790356) (lf 7600833256674315042832) (lf 409642)) (node (lf 1318945) (lf 15638241477) (lf 8043735281518988918842) (lf 9224480056511715786868)) (node (lf 2023607) (lf 68727731871803) (lf 1071931485487005704) (lf 2023607)) (node (lf 179226167328839) (lf 3195205) (lf 3355787284) (lf 179226167328839))) (node (node (lf 82209907429036952849055752) (lf 5973286937) (lf 7600770212876601507868) (lf 1126007667169984562)) (node (lf 1491118) (lf 16846250187) (lf 882794047046451212) (lf 1491118)) (node (lf 67623924949035) (lf 140204578889967) (lf 909804095509250060) (lf 67623924949035)) (node (lf 1486246157188956235) (lf 3539291) (lf 137447141163028) (lf 1486246157188956235))) (node (node (lf 14362787992) (lf 138003407855771) (lf 9298140883638609985564) (lf 15570108466)) (node (lf 11812577420) (lf 8255365235) (lf 270356) (lf 11812577420)) (node (lf 12819325111) (lf 3482023) (lf 9529622542) (lf 12819325111)) (node (lf 1695823) (lf 3457393) (lf 14093533204) (lf 1695823)))) (node (node (node (lf 9597722763) (lf 7718215763) (lf 6420169578360718196752) (lf 1125984577425653786)) (node (lf 981886983952629915) (lf 1827033) (lf 9297969755648862617644) (lf 134153975529546)) (node (lf 29140480991253) (lf 139654621749462) (lf 1071967772794011722) (lf 29140480991253)) (node (lf 178126521434181) (lf 3522857) (lf 115458251046926) (lf 178126521434181))) (node (node (lf 43433863553039) (lf 1761367) (lf 7527172381168909221904) (lf 13153894442)) (node (lf 270353) (lf 136904835899561) (lf 9371927876426256826426) (lf 270353)) (node (lf 3825541145) (lf 140204578791643) (lf 9127215112) (lf 3825541145)) (node (lf 48933166964805) (lf 3211591) (lf 344084) (lf 48933166964805))) (node (node (lf 7674638256168252850316) (lf 16711885015) (lf 6641584557038233780252) (lf 1071965570347876402)) (node (lf 11879653513) (lf 140203907735759) (lf 88520215658510) (lf 11879653513)) (node (lf 138001528610971) (lf 1056895) (lf 107761535320076) (lf 138001528610971)) (node (lf 8043708269824413548682) (lf 3440993) (lf 1071964470836232212) (lf 8043708269824413548682))) (node (node (lf 10330573028833030774792) (lf 6241869909) (lf 8043618172535514284062) (lf 16509747250)) (node (lf 61026049810447) (lf 8255332403) (lf 135250735710228) (lf 61026049810447)) (node (lf 516145) (lf 3293449) (lf 882783596853936142) (lf 516145)) (node (lf 61028197523471) (lf 3252619) (lf 15570108436) (lf 61028197523471)))) (node (node (node (lf 13624270987) (lf 120410953392339) (lf 8043483056850111528976) (lf 9224470999834437779482)) (node (lf 103914386186381) (lf 1712289) (lf 9298113870836938735660) (lf 130855977467986)) (node (lf 12617973941) (lf 113643749955258445950812216) (lf 7748263089678137262088) (lf 12617973941)) (node (lf 954875284611965122) (lf 3309867) (lf 9224480000436622770190) (lf 954875284611965122))) (node (node (lf 1216014783430770703) (lf 14564384979) (lf 8043483061248158040088) (lf 14093533226)) (node (lf 1319057) (lf 8255299691) (lf 725157614459142152) (lf 1319057)) (node (lf 16711622839) (lf 114852675792889672658288700) (lf 7231763265011608305676) (lf 16711622839)) (node (lf 57729259986953) (lf 3342663) (lf 107756703334420) (lf 57729259986953))) (node (node (lf 417819) (lf 1794139) (lf 7600896313666168111132) (lf 1098989367538040882)) (node (lf 15637749897) (lf 111225898279995991730552880) (lf 10805690382) (lf 15637749897)) (node (lf 4094009373) (lf 2105599) (lf 130851279847436) (lf 4094009373)) (node (lf 1679437) (lf 3162467) (lf 1071965570347876372) (lf 1679437))) (node (node (lf 2080612379) (lf 6376087639) (lf 9371783745845017919518) (lf 1108019656671526962)) (node (lf 16040583343) (lf 68727597867061) (lf 111061479538724) (lf 16040583343)) (node (lf 1564833) (lf 3440913) (lf 1098956382188945422) (lf 1564833)) (node (lf 8191291231262545068174) (lf 3506553) (lf 16778215444) (lf 8191291231262545068174))))) (node (node (node (node (lf 22541666230281) (lf 7583965201) (lf 3416479) (lf 1126035154961088532)) (node (lf 50031738724379) (lf 14967070927) (lf 9298140884738121613342) (lf 130855037943876)) (node (lf 7583703057) (lf 139104933028021) (lf 2105394) (lf 7583703057)) (node (lf 1450145) (lf 3522841) (lf 107761669537806) (lf 1450145))) (node (node (lf 1207006484530167821) (lf 1744981) (lf 8043492064049366286352) (lf 108856349179946)) (node (lf 10551960982613844549658) (lf 1876163) (lf 8043618185729653817398) (lf 9224471030620763357266)) (node (lf 16577405111) (lf 2056315) (lf 909801896485748744) (lf 16577405111)) (node (lf 1468220762757857351) (lf 3522881) (lf 3355738132) (lf 1468220762757857351))) (node (node (lf 9346855575561) (lf 16577716439) (lf 7527172385566955733016) (lf 945863679390810162)) (node (lf 12215238824) (lf 7181262891) (lf 1044923633363648520) (lf 12215238824)) (node (lf 67624059232283) (lf 69827243729007) (lf 945832893064839180) (lf 67624059232283)) (node (lf 7969930299079227113608) (lf 3342667) (lf 130849266090004) (lf 7969930299079227113608))) (node (node (lf 12215107736) (lf 104576584825608357357961242) (lf 9371783744745506291740) (lf 1098993765584617522)) (node (lf 1417261) (lf 8255348851) (lf 108862456250388) (lf 1417261)) (node (lf 4228309023) (lf 3318163) (lf 882783596853755918) (lf 4228309023)) (node (lf 112713566560397) (lf 3342691) (lf 1071967769371164692) (lf 112713566560397)))) (node (node (node (lf 92369178460297) (lf 14027432081) (lf 3539327) (lf 1071941381091901466)) (node (lf 6107389979) (lf 17114587351) (lf 7527172394363048755240) (lf 9224480031222948347974)) (node (lf 7717969971) (lf 140204444672215) (lf 1044943976006484038) (lf 7717969971)) (node (lf 1663171) (lf 3227941) (lf 9002920913168100835342) (lf 1663171))) (node (node (lf 1171471) (lf 119311307530437) (lf 7379481334988652527632) (lf 130849266090026)) (node (lf 270367) (lf 16443547845) (lf 8855419042361449857082) (lf 270367)) (node (lf 3825655833) (lf 69827243499579) (lf 909801896485928968) (lf 3825655833)) (node (lf 117661167575234) (lf 3293509) (lf 107756703268884) (lf 117661167575234))) (node (node (lf 79724190736521) (lf 8120901657) (lf 8043492070646436053020) (lf 909835981346619442)) (node (lf 1384489) (lf 137454927306954) (lf 1157532865769537548) (lf 1384489)) (node (lf 67623924949019) (lf 9445881521099733975230) (lf 9395650572) (lf 67623924949019)) (node (lf 1486246157188972619) (lf 3318163) (lf 909834881834975252) (lf 1486246157188972619))) (node (node (lf 14362787998) (lf 138003407790235) (lf 9371927859933582409756) (lf 1071984262045827122)) (node (lf 12617883788) (lf 7986896979) (lf 1056788) (lf 12617883788)) (node (lf 12819325103) (lf 3514795) (lf 1098956382188765198) (lf 12819325103)) (node (lf 61028197556295) (lf 3506545) (lf 1098993765584617492) (lf 61028197556295)))) (node (node (node (lf 10403029131) (lf 6107619411) (lf 6862891436130552741904) (lf 115459056353306)) (node (lf 981886983952621706) (lf 1827025) (lf 7600878308063751618604) (lf 137452510462026)) (node (lf 64324987412517) (lf 139654621749430) (lf 1098989370558283850) (lf 64324987412517)) (node (lf 178126521466949) (lf 3162411) (lf 137448483930126) (lf 178126521466949))) (node (node (lf 43433863667727) (lf 65426781003847) (lf 7600959357463881646096) (lf 909835981346619434)) (node (lf 1319071) (lf 136905372803241) (lf 7600977402648716738632) (lf 1319071)) (node (lf 8120639513) (lf 1144052860663447770) (lf 111059801817096) (lf 8120639513)) (node (lf 57729259987013) (lf 3227975) (lf 130849266024468) (lf 57729259987013))) (node (node (lf 221205) (lf 14564368585) (lf 7379472334386467536924) (lf 945866977925742642)) (node (lf 15637815465) (lf 140203907735727) (lf 882794047180668942) (lf 15637815465)) (node (lf 104466222637210) (lf 1056893) (lf 111060070252556) (lf 104466222637210)) (node (lf 8634004080183119200394) (lf 3490145) (lf 909835981346619412) (lf 8634004080183119200394))) (node (node (lf 84628054252200188107194376) (lf 6241869901) (lf 8855274911780210950174) (lf 16778215474)) (node (lf 11879702671) (lf 7718199347) (lf 137449758998548) (lf 11879702671)) (node (lf 1056831) (lf 3293453) (lf 909805195020812302) (lf 1056831)) (node (lf 131405666967755) (lf 3424633) (lf 15972810772) (lf 131405666967755)))) (node (node (node (lf 13624369291) (lf 981902380739748034) (lf 6346391609265000529936) (lf 9224480007033692536858)) (node (lf 103364831715468) (lf 1153043564894748832) (lf 9298276000423524368428) (lf 135254024044626)) (node (lf 16376070325) (lf 113643749955258445145505848) (lf 639585915219591176) (lf 16376070325)) (node (lf 1026932878649893058) (lf 3326251) (lf 84665750994964) (lf 1026932878649893058))) (node (node (lf 96216999387275) (lf 16577667287) (lf 6862900447727854010392) (lf 1108000964973576234)) (node (lf 160531650773029) (lf 7449960523) (lf 88519813005320) (lf 160531650773029)) (node (lf 12416524441) (lf 14020102025499227422780) (lf 7453124193896525578252) (lf 12416524441)) (node (lf 57729259970569) (lf 3162443) (lf 108856349179924) (lf 57729259970569))) (node (node (lf 679963) (lf 67626206978075) (lf 8043618171436002656284) (lf 1107996566926999602)) (node (lf 1044936280432255112) (lf 13577380161131920359472) (lf 88521021014036) (lf 1044936280432255112)) (node (lf 8389107741) (lf 2105597) (lf 137448349712396) (lf 8389107741)) (node (lf 44535388921925) (lf 3195235) (lf 1107994367903711252) (lf 44535388921925))) (node (node (lf 32437673631771) (lf 6376087583) (lf 7527172388865490616350) (lf 1126034055449444402)) (node (lf 16040452239) (lf 66528305913909) (lf 1318948) (lf 16040452239)) (node (lf 1548473) (lf 3490065) (lf 1125977980355821582) (lf 1548473)) (node (lf 8781587041621250719886) (lf 3187075) (lf 1108016358136594452) (lf 8781587041621250719886))))) (node (node (node (node (lf 40133852274697) (lf 14027448525) (lf 3359103) (lf 84665751126042)) (node (lf 3959676955) (lf 17114587355) (lf 9371927861033094037534) (lf 137452107808836)) (node (lf 11879702673) (lf 136905641205973) (lf 891820489163980868) (lf 11879702673)) (node (lf 9445588753034933305504) (lf 3522847) (lf 9224254820455253835790) (lf 9445588753034933305504))) (node (node (lf 112709673787531) (lf 46734814781461) (lf 6420241635954756255760) (lf 111055640870954)) (node (lf 10671579279) (lf 15705342146) (lf 8043681238323460374586) (lf 9224480037820018114642)) (node (lf 1564855) (lf 69827377979483) (lf 945830694041583624) (lf 1564855)) (node (lf 179225630408775) (lf 3547567) (lf 115454224138260) (lf 179225630408775))) (node (node (lf 82209907429036952849072140) (lf 5973401685) (lf 6346391615862070296604) (lf 13153894450)) (node (lf 1425576) (lf 16846282987) (lf 725157614727577612) (lf 1425576)) (node (lf 67624193450011) (lf 115457138711704186634616894) (lf 9395404812) (lf 67624193450011)) (node (lf 1663051) (lf 3391829) (lf 134148203626516) (lf 1663051))) (node (node (lf 14362591384) (lf 138003407855819) (lf 8855419025868775440412) (lf 1108000964973576242)) (node (lf 24741897609229) (lf 7852679251) (lf 111061479538708) (lf 24741897609229)) (node (lf 4228243487) (lf 3350935) (lf 909805195020632078) (lf 4228243487)) (node (lf 936861435992506508) (lf 3211631) (lf 1098989367538040852) (lf 936861435992506508)))) (node (node (node (lf 109961364504713) (lf 50033618231379) (lf 981891933633462330) (lf 1098962979258777626)) (node (lf 837756402579759242) (lf 14967038111) (lf 7822230229749414133804) (lf 115462277578826)) (node (lf 7718002739) (lf 140204444672183) (lf 1071965573770756166) (lf 7718002739)) (node (lf 1728707) (lf 3309861) (lf 9076707889463073259534) (lf 1728707))) (node (node (lf 25840603766799) (lf 134704470319301) (lf 7527055287578597376016) (lf 137447141163050)) (node (lf 270365) (lf 1908841) (lf 9150566947541339553850) (lf 270365)) (node (lf 3825639465) (lf 114248139087094465260372026) (lf 909801896485994504) (lf 3825639465)) (node (lf 117661570228418) (lf 3342661) (lf 111055640805396) (lf 117661570228418))) (node (node (lf 97316511015053) (lf 14564384981) (lf 9297870667660967264284) (lf 945864778902454322)) (node (lf 57727112224777) (lf 1957999) (lf 891801246301208588) (lf 57727112224777)) (node (lf 67623924883483) (lf 9445881521099197104318) (lf 1098955282677383180) (lf 67623924883483)) (node (lf 120410282221707) (lf 3375457) (lf 945863679390810132) (lf 120410282221707))) (node (node (lf 1253401) (lf 1126021967331868874) (lf 7379481342685233922078) (lf 15972810802)) (node (lf 1433647) (lf 7986896947) (lf 2105364) (lf 1433647)) (node (lf 17114325175) (lf 3547567) (lf 1125977980355641358) (lf 17114325175)) (node (lf 43435743043599) (lf 3539313) (lf 1108000964973576212) (lf 43435743043599)))) (node (node (node (lf 13624254603) (lf 7718232147) (lf 7379400270195359711248) (lf 134150754304026)) (node (lf 15944730714125) (lf 1826977) (lf 8043618180232095678508) (lf 9076897073632771997770)) (node (lf 64324987412501) (lf 136356019486902) (lf 1108000964973576225) (lf 64324987412501)) (node (lf 125908377215173) (lf 3195179) (lf 9076897040647423164430) (lf 125908377215173))) (node (node (lf 1216014782356914191) (lf 12618104422856315822162) (lf 7600977371862391160848) (lf 1126008766681628714)) (node (lf 1319069) (lf 136904835670185) (lf 137449759055994) (lf 1319069)) (node (lf 12416639145) (lf 1144052309766652090) (lf 115457848393736) (lf 12416639145)) (node (lf 40136939708425) (lf 3260743) (lf 135247849406484) (lf 40136939708425))) (node (node (lf 417813) (lf 16711885013) (lf 6862972507520915324956) (lf 13556596786)) (node (lf 12416524425) (lf 132507191861423) (lf 891801246435426318) (lf 12416524425)) (node (lf 137451705696443) (lf 1056889) (lf 115458116829196) (lf 137451705696443)) (node (lf 8634058123378647646346) (lf 3514795) (lf 945864778902454292) (lf 8634058123378647646346))) (node (node (lf 972878685320454280) (lf 6241820701) (lf 9150422816960100646942) (lf 1099009158747635762)) (node (lf 131403519221903) (lf 2007157) (lf 88521021210650) (lf 131403519221903)) (node (lf 96718788214909369626001440) (lf 3244303) (lf 9529802766) (lf 96718788214909369626001440)) (node (lf 131406606491851) (lf 3449251) (lf 16375513108) (lf 131406606491851)))) (node (node (node (lf 42333143965709) (lf 117661972979906) (lf 6862900443329807499280) (lf 115454224252964)) (node (lf 34636696870927) (lf 942187) (lf 8043618181331607306286) (lf 9003083080138081812562)) (node (lf 16376103093) (lf 9445854497302812229816) (lf 78074452492296) (lf 16376103093)) (node (lf 1026937276696404162) (lf 3277107) (lf 945840589646282772) (lf 1026937276696404162))) (node (node (lf 783713206245908618) (lf 14967038163) (lf 8043492068447412797464) (lf 15972810794)) (node (lf 160532187643941) (lf 7449960491) (lf 882794046778015752) (lf 160532187643941)) (node (lf 16711622825) (lf 140754468946164) (lf 78074720927756) (lf 16711622825)) (node (lf 114912455598217) (lf 3195211) (lf 111055640870932) (lf 114912455598217))) (node (node (lf 679987) (lf 67626341195803) (lf 8855274910680699322396) (lf 1126010965704917042)) (node (lf 1342130966160048171) (lf 1153054011731607728) (lf 10804871188) (lf 1342130966160048171)) (node (lf 12685107357) (lf 2105593) (lf 693632409685622798) (lf 12685107357)) (node (lf 51132458688581) (lf 3228003) (lf 1126008766681628692) (lf 51132458688581))) (node (node (lf 50029859676187) (lf 6375989279) (lf 7600959365160463040542) (lf 1126035154961088562)) (node (lf 1071961176731410574) (lf 68727329169461) (lf 1318954) (lf 1071961176731410574)) (node (lf 1548465) (lf 3522833) (lf 945833992576712718) (lf 1548465)) (node (lf 8781650092016033906830) (lf 3219847) (lf 1126030756914511892) (lf 8781650092016033906830))))))
set_option maxRecDepth 524288 in
private def p11424 : Prog := (q (q (ReplayFast.packedGroup 6 0x74a188c20704461b1c110423b8476087216dc2c903b106f605a80b908a103b60de81b5098103ae075817f01d90a3615e86d680e7041410282da809304d4126807306f6012212ac255049e06b20b7c16f051a0c441a84127824e032a326c65303e207cc32646538cb207bc329420b8506082a1d1c3a306751b9e07e80ca8dcb06dc0c8413d827a0192371c2670445094606d80c684170944105408f82ae023a363c24f05170a2c0be431386960c4a277c26703ad115616384648853090c10f42b7827e0ada12cc259028201da20bc417003e008c214441788aa008420b448988ca0d0a229c25906451106220848900c6114a1eac26704410a7627786c682a313bc0a8420b89de082a132c4ef04c9061e27783d482fb13bc14e411f89de061a08ec11f02fa047221bc437034d1b860ed81d583d6075236fc3e90909118e03f846286c70d8c0604347850205a41a346dd84d6024236dc14b0d5d141617582a087d312c403e846a852307841f4427384e60a42277c4ef00ae141236cc2e305410f4e1e980e08747100c1d143a98752064a1c4c0e7071111be0da846e880b10140d3446f88de069a054c17101511b5e0f681c8804b021401246d5844a087a369c26b04451ae60c784068baf063c1fa438d8bae015c327433d87be0a841e0839906790cde12d822304661ae219ac2250441058619b833502c20d0a09dc13b063d0cf60f7833c86c70d8c1c6433d867a069a13ec3df05420f041d681cb04b608841128194814b09f405246d184d60882367c22f043d1b3615081ef0869036606c812301911b2e04d808e86930b1c1a440d581aa031a363c091016e0a722ddc0590b751b061bc839a87d70fac35c46bf81e6037a35cc1ed03551ade1f581a88d67062415582a68d6306d40d446a7837606a22d2c0590b89137e0f786bf0391054e053803e82a305440a9818687fb01642d243f3819e02f21f8c0fd018d0f8e06580c901de033406f83d38d8e02f21e8c367017a0f3e06f83cd819a03bc06343cb802a0d7e0c48000869306241e5433d839206c40ed819c815b07bc0d540a5815a02920f4c18903d102be12480ae863b0d5419e42b786be0ada18dc357063902ce1a9834881630d5c18d404b8166012a03ac0b100e901c6058807086770d5419d42d986b20b621bac3cd06e90dce1e68372874b0ff41f842a187c60a82148c3d305210e8e1e8829086c30f3c1484177874605da1aec1890d7501260598048808f02cc02342dd86b20b721adc18907e506760c4819c80a702ec02941d5831a075216fc36105bd066e0c4819a834306240d0421f831e087a10ec18f043906b60c581ac8443063c11041d1831a07420ecc18d03b101de05c807683a706340e941d7831a075a1a1c35d06850c8e1af832286a30d6c1a8432186be0c8218fc35f063d02a605a80a8869f0d6c1a7434d86b60d321a0c35d06810cfe1ae833e86df06241b7436982ee0a441b483a4874f05dc1d383a4809b004c026802a87ff0b041618638852b00641ff41ff83fe0a5433f82f50d4d0a5617882f30ccd08d6160823504c21b020ffc2ed05de0bac33441fd83fe0a540fe4487834e0e2e1d9838a87130e2405e43db87b60a821b2c365039a096c243822289670af4362448784661ae2111c18f04450efe1df81cc88f712840d3446f880a0642204c0a708110de61e6837888db06ac21bc3b3072d10060608389854211bc1c4432f865e1acc2004435873206aa217c0a700d90f861f082a087ff029c02143e787fe0f9a1f2c3e505410f761ee82a0884706d40c843d7885e10dc01a8422870f00cc21a40af815e018c09980748417082c14e42db86b20b6a04ec0b701390cf60ae833c86df0aac26f426584a20a2c104829c814b0294132836f070d07a60f4819a86fb0f5c1be4047820a08140234073816201ca232c2a9054d1146120806687ef0fdc2368465011611421fbc3f708f601fc25943f7810a01f424343cb855a0a9a1c0c14f01c10dee1c083f706f50e0e1eb83828037006c000436f86de0f2a270c0170001137e0e0819c86ff0dbc1bf43eb8d6e0a821f4c2a107d207221b5c36b07d50e4e1b78392899b007400044cb835212860c984058d7a0ec216ec105040a0b72201c405080511fe35880e0875b0f341d6438586de0e121d4c2a1075211be1fe83da8813006404a4407802a00021b8c3fd06e10fd600c800087b3046406041af831606ba1a3c291068e101c1e743d5816e057c0b58186878f132c266818685c30d8417043a1874205da019c3c7006600c423743c788fe00bc250419f8312067a1b4c36f07b109ce1b483f4845709cc13d8247041e0a4411583d1080a0f1a1b6c36d07aa0a42203c409080d0fce155819e856f0adc19143b5858a16ca1bbc4df09c2061a01dc03b076a0fcc1bb43c986960c621dcc2c7054d0e7620483c887330f341dc436386c60e621b3c36707391b1636282a087830fcc1e0439186ce0e42364c0c10d8f0e54356c3fd07110fa635683c0873f0fa41cf46c587c60f0c0e643bd877a06421e1c3cd07850d961e182a106ca0f8a361c1ed0d83073435fc1ab077f0ecc1df43bd877a1af61fe83a88d77004c00046b9854206ac35bc3dd07670ffc1d9439987320382357c2a10d5e038a35ac3f307311ace1b183df87be0a82358c2a10d5f0e64356c3f307bd) (q (ReplayFast.packedGroup 6 0x6341658464849b036c064424b831a006a031c2bf00c505de165817682b70b2c0ad4129825203e4065424985920a9a11cc2390d120b1431b423985860b0431a4205858a0af431641c9839218e2100c20107fe1902101c20305820af435442038d2a0aec348420185860b1434a414d829a1902071c0f301c5076617782f30c0907562d582ef0b6d074e33382e30cc90736308812385d6184a015c1230055072615f8690832b0af4162863e82ef09b40eb4175855617ca0b9c1ef077e02b2021c1eb008505b62fb82a90be505a633582a90ce1059e08c867082cb04ac1f1416382c60f6a068c0d107260fba0b1c6bd0845057617482f30d49056e13681d8828b06dc0a2415983b607540d34137819604dc06340e1829203820a3c66f057e18aa0a2c4050dc9050606380cb026e037209ec1b7034d04ee15f863a826b0af41f54133836a0b0c1d4408d811a1622098c2c10ca504b615f83e4820708e412a821e813f026404f858a81330af404c410183b2130414540c5824604f406440b382da032a015c0d7019100a60148163005502c602b8566811302242b681130b0502be1d781948157048406240a380ae1472050c12b06960f240648315047a0acc09f8322813f0afc2ba4099858a15e204bc1b70325024e16281cc811b0b142bb406f80de0022045c1b70995022608a81190ac501d6133807506220762042c2c10b29020e16081b5075102062ca82c10b1101fe0a580e080fb01642b1407b802a0a7200bc01703a501d616584ee80e70b140e440718282114a034c12b0195018e07384008097090c111404980ae1372023c22f0441001e05a80b7012613e4023808d000d011e00380b5016e011c0418448808f0224003c0b5016e01cc2398047095a001c0b4816707ee012c24f4007816e01cc22e80b508e6103c14d8185008e12b416f82e100920fa40ae8279059e02e42218007095e093409a807b017610c403480ab00c60fdc14080b3081610341b683a70402040425482d7093d018e14d818505be02ec21880b508e602ac02582d3093e12a4080827f04020da2024c181068211541a14047817201cc2218007095e093409a807b016e117405d8431016a11cc0558181030a04141028049008e056c0748496809302e422180bb086202d4239809f02ce0594024849f094a0014061848a808f011c102810506d205dc04c838300e1011e08280a3014205dc1be8383008d001e03d8073081e02e422180b708ba02ec21880b508e601a414c8183015606040318007026604b4098848b094a128c15a8075095a0fdc102828100fa0d0c18f82b707d20c2c253827904960d1a03ec0b9088602dc22e80b508e602ac17b8309060a12ac1f4827704920e8a03dc073081e02d42398069016e060414d818506b20d4c1aa84b7095a0fdc1f4833109120b82003c07300f6018c03e80b9088602dc22e80bb086202d42398069015606040bb83a10706100c003848b000a02bc255807f06860fa413c831c800f01cc03d806300fa01a4003407b881e02d423980b702d205941fb80750949018e05b807308ba02d4239818102b20574251807b07d1001e05c8443016e117405d8431016a11cc14c80ab02ee0e841c18403000e129c15b807f095609240318070800f0e0c1be824b000d01fe17b830307d209e419d407d817610c4081810509160ad4256407b860a0d0a03ac299052e060c0bd830f06420d4409d404b8536061416a82de800f001c1018075012e012a039c081016a02dc043844c80d30a5c05a817b01720c9403d834d00e60c3c186806880e701ec0c08325068202d405b807300fa022c042832b089d01f6192829702f60d34185834f017602dc16c807d0162051c03f8415040a080422f82d308b502c60a2824d026a0604192834102ea0d5412f825d017602ac05b829b030a09cc1b682af07f60b84058833906d205cc03f8415020a117a0b9c0bb016a107c082847480fb0c940a2829702f60d3c167834d061605cc03e42d9816a02dc23b807f08c105d605a80b708c505ce05d80b7028e01fc0b3841508ae081416a845e828f02ec05a841f040a080423a82d308e1051605a80b7017210e403f843c80fb05cc0ba825f04ba02d405580b705360614126827306da0abc1f682e105b211d403f845e80e70c9414b817b00f60d3c1678181068202ec05a80ab0536061405c807305c20cb403e8473086212c422184af095a0d540ae8135049a0414102832706fe0e141d3809f008f011c04b807080fb02ec05a80ab028a051c18d807d09061214212832909010cb605d80ab016e02e422e846b08d2106c21d8467028a051c194c355026a041410283a7064f0fbc16c4073864a0a5c0bd807b069a0c2c1a7818106820abc039814f09fd0c6e05a80b7017210fc03e843a84e70d5c09a824d04e60c6a039c2cf017602d405580b7017211cc21884b108ba110c257835504f204d4126831b07f20fec1b58073095a0b4c254827f04020db215ac29b030a0ad4170407b816a02dc1fb8181064a0d041948327016a11cc05b807b08b90ca605a80b7065a0ca436f4327816a02dc193846388c611e232cc0e70179194e0da86b685a303cc15f82d086a30d3422a8350841304ac37341ad835a08240d74363853e0d8a250c4a1034913060eb820703b1114615f82a086f709a411141d383ca) (ReplayFast.packedGroup 6 0x50e00e814281c70afc071413985de04e20b1c2f502c5049e0968367050104962b8853f01ce15da032c00b00c903e607c85b2820f01542e440f98b52039c2a340f78b52015c31040db836a041a03dc2ad00f5028605083b8816705ac05940c784c20cba054c1e3005d01de0da81250d61014e0358259062d013e07c8126807b019411e80768067063c1dc401181b60042013c2890151004e00980a7004e008e01180330d95009e00980f7009e00fa008c0c7031207041b78011041a000401e802700a5057e13481e503c60074116802f02be0a3c1bd415f812a0276048815f0139059e14081f3086d037e07380de82c70bbc17486a282b306ec24383f282ab016c02f80570b3d054617986da8107020c09fc05700b61682041c05701da012404185e2826304c4150407f81ce01fa05dc1ef06c9020e0768159027e090c36980bb0106015c0a8860305d205520a8c0ed0176015c17982c102a1056607680bb00ae0bbc0aac3b502a30a9413e81e1080e151a0a1c019011904fe02b85f882730bcc17486aa82630e641d681a9024b08cc36a81928243039c23f411f858a18ea08dc05700be169a08bc399075a069c3708190820f0f740b183b302b1040e07986ae817702ec076410180ae017c2f040bb809202ec05a404984d2012411140bb80ae04040ba85a900ae020c07f80ed076a17dc27584ed01760ba41b2810303d607b42b585f501fa0a52081c1ef07b60a8436286ad074a0e6405f81a7015a06e4158822b0601040602b85d081ff015c02f85eb00ae00842ec401584860054214402184820082041c2a900ae17cc07680830482015c02d85a100ae0ab42e880ed00ae0ab4041823301fe1b4402480570bb2178c2fd82f3026103fe11285d104ee1762024c2a304d200740244083810603b602b805f0bd5020e02b805b01da087c1128223055a0bdc02b805b05e616840b685d104d200842f180830bb10086010822281db168436985fa8093012411040d181a20b72074c17902fe03fa029c10700a5037614f84de81af148c02c853081a70ff430f40c980ae17b2061c5a30226183a05dc0bb0226059a05dc5c3022a17da05cc20f048e08da05bc54901ce182205ac0570bc5019e0538066811f034c06b802280f708bc002407580be189a002c21f000a0682038c00504d901260028100806b001403a4033800a0542018c00504c900be002817c8047001408f4021800a06bc14281ad020605f200fc30704ae01c4191812500d5005609580c9062e0acc09f830704ae0c8a007c0a7085e019c09c8076801b0f140394005800a140a003c0e706c500160028021037a0a72002c04904fe02d405b8021012202ec05c81bd002a05ec033800d001e08cc1108225003a03a4003818102ae0a6c14b829900f600640c78185003e031c07f800508aa08c2002c29b03ce0a5c0fd80ed0046135425d84d9098e078400240238536079c0c180bb016e06040c2817b0556105c1e384d103de128200fc0b50172019406180b9016a008405b8091017606f400a800d001e0a6c00e8297053201ec0f3801903f603a401982af006a00840de8297053607ec00f802e801b0a6405d829b017200340e24015804206f40c78023016a06040bd80b9002a06c40328067024208cc0008049000e050c04780dd003208840ab8035045e065c15382c7006213f41db839f0222015c08a84f081bb001c0c0817b02a9023e0c0817b003a0552024c021011e09a4024408f817202d4033823304b6023c01a8057030606040c2817b06ee0a2c273408f8042063c1fa827e806307c40d24015804202d405c808f00ce005401a8181053605ec00c8013049605540e181e8802b09fc0168021037a0a5c14d808f017202d4033818302f600c40e381fb03de08cc05d800f0302061400a80e900ae12f42648377008a0b1415a84de8063037410d801d0061037605d80b9001e060c0c2835b033e066c06e8221039e13ec2618511019e0ab40c180b7030202e4273811b022e110210dc18102f6086c13c408f8092023c010403580ae134a018c05709cd008602f8020805f015c25e402385de008c02b84f28047008c12182f3005e015c27a402f8da609fa011c2f50043015c274401f817602d400f804507ad007e05d80b5005e007c0108023083a00d42134021817602d405b8413006a104200fc0b5016e0084018801f088d00be15a801f005d0ad605d80b70856008c20c42af830606040c2817b0972133c0db83c6806700cc26d42ab817602d4219847d006212d208bc50109ce045c28a4005817602e42468445000a10ca145c2c502e503b614580ed0a0d0a7602b84e481bf0b1406f428b81da14240dd84be83e30a2c28581f10a1d0a2e0f781f30a2500be05a80b708b200bc225408f816a02dc0c0817b0dba023a074c181030a03a2140c2bf0d7d07c60f681f109ad070e10d8006801b003406d81c2806702ec05a803284ff09fc024c05b009109fe271805509ed03b607684c5036e1432019c03304fe10b401a842084ff02ec05a838684f305540034277836a132a139c0d301ea031a127c18d099903ee07d8126841704ac0644101849e04020d0c1a1033d072e0f081ca83430684105822084db093c0be425f83ca06720e4c195039101d6165807484bb0b0c1c0415d85ea05720bbc01d02ed056e00e815a84ab))) (q (q (ReplayFast.packedGroup 6 0xb141f2839100f606e433883d90b8500a62a6866f037a191a00cc0590052014400c402980b200a400580210ca100a601681c700b200a4005818f01ee019c1f880cd0d7618ac1c4854c80cf00b402c806700a2074413181cd0325019e00580590bae053a032c18f08c9017602b85fa80b304fc028c5d70015013e2a580e7079e0e22026c05b0c2d00f60db86d302361b42016c24b0cae092c05a40198246053417581070c21002e005801903f6198200cc00b03f60682009c27d0d1d002e1188661046218ec00c820901a60064118803d058a002c02b802d0362016c00981d0805b0fc406680bd0d5a060c2f740198462198411881e9005a08c4069824b003100360cf81e1001901060cf80ae807b092c08040198392003c0058557027e006401e402d8462198411880d304961a2c0e4802d0c761a3c13c800b07be0a8435a83c10732010434d868303a207b414681bd01c204f40ed804d0aad010615083990d361a0c0f681bd027a155c00c8536805b083c016827f0081010e0dc83e28057169410b821902d9008e11385be803309cc00c80a70056013c011401381fa04dc07d8012808317ac08980c10d5a0f6c09d869a807f16cc15f85f48053092413b8626801f039c0b2400b801606b40d3800b8316002c1c681a70496003c005838d0016079c005805d0082092c0058239030e00a402c85db0bba16f42ea83450296031a014c2830017002c0d681a70017092c005800f841200a2005c03f001e092c00581f5008601d2005c0fd04a2002a021c0590b6a16e40e085b6807f00fc020c00f01fa0944125800a807f010412582030032029c01481ff001e0d7c117803f00a2096c0e680430266052c0324051814e0064048403f803208bc053805103fe036401f824d01de025412d806502a207343314065839a1a82020c24b00ce00a60948019014e00f4095820b00da023c0328245008207e4103826f00520272033c0cb0032092c0ff835f00b2017c09980670b91014607a8050801f029c00c824b001e0246204809d0122026c05981568197032c0ce803c8197092c02c805f0b921714033c5cb038216fa01fc0d5019604dc1288019014e003c04a400b81fa04dc1f886e7021209cc00c80a7012a00fc098800b00cd04261f880fd00320504084815285130bd41788678850b0bd4178862e850701642ef427f84fe18ea0cdc2c30c59061e17682f10d1904ce33186790b8a18b4324866d044e04ca062c15d0cd20b943324095812a061c048400f826209bc149800e813b029c00c809d081100f6053812b00da031401e4171836e0a12098c28304dd03a60db813080d3090c034820b00da05c40744027848601a4025802700d9046e119819a8037063c00d40e981d2023a035c12b00d6082a029c12b0486014a069c11b01a5011e1348046850f07cc1684285822e0a820fdc05f004207ea13fc1b106ba164a093c0e7024d09f615e869a84f31984107c2ef0d39074e10781d280871abc36280ef008509de16282c30cbd09c6041803284db096c0e5422984521972081c2bb0296040a132c2c304810986162863284bf015c2b2422d85e60ba42cc4139827208b2090c14b02410966162862a84af0bbc174859684930b14160862e845b08b417282e30cfd08b633d82eb0cf9041633a82e50ce1034608280d0805f08b4017420f85ea083a123c3d301ce0642096c2ef025909060cf83e48317062c1fa423d877a01ca028c051007d06be11881af03a1064e02a85c481cb0eac0c983dc809b03940268536846f015c2f0420d8462083211ac6610463017c0d0421587ba1b141d98215035508be2f080570ca907960f281d084571b641cc813c83a7058c0e9405d80ba0742114c2e90d2d087e02b85b284370bbc31e407d80fa15fa109c2330daa025a108c0570ac1007e0c783b9048610a400f8312815f0784057420f85da0b9c33d4199858e1aca02ec05d0331083633081fb80ae17aa0fac1e90c5107c60f2860a83d3015c2d841e780be18920f2c05b00aa170a0f1c0570ad1066602d864e805f066401741cd83da12ca031c11500c5048e0e6812305e618720e7c2bd039d02860c483490141074630580570b41035607a80d4802b090c00a41cf83da0a843628399066d071610881a883870bcc174861a8327084c0c941c183da08d2061c115018506fe02b855e82470bbc091406f83c209f2035c06b019a01ba00ac18f025600541118319054e0a1c1998270833b04ac1264071833a01c205cc27b0171032602f80c8837b07b414841b981ce15320d9c0550b55053e309814d80aa172a0a4c14f0292053430441498296052430c414f8c5619d40a7860a805f0b240e881f5005d06c62ab80e70c4500c6018825e833b06fc0ce417985ea05e20d7c0550b8106b630a80550bd5069e02c805f00ba16720d0c0590b85067e073839107a105d60ba838b0d4d066e11284ca832f015c2a3419181061532071c1f308da038a0c2c01d006905ce36780470466096c0b9418385de0f6a0c0c2290366064a06fc38f073619641e680de82d3020c0b4417f831a13820b0c2a302c100be0fb802e82fb1b0401c417b82f605f424c82ff093905f617e82fb093505ee249849105f2123a08cc677023217120bcc2e705e219f2036c12b00d905d606780be82db0af43614151858605420b5c18d0491) (ReplayFast.packedGroup 6 0x1ec02b80450da6090c3004017832a020c19e40118036004c0048011002e016c0e886b900f6007417782e905e608a400f8698803b015c0418033040216bc2f381150802039c2aa4017849e0074012801700b6070a00ec2ad02d5005e012805b002e0e441f286090586186200dc0210026006c174801d049e01ec349401d8042004c00d807b05d2013200dc13f049e015c00d85af00f217a200dc6d3046600dc2d7401782fe02dc06180c0802700b400e802100be004c08f82cf00ae020c19e82f300a20d242f840138042007402f81c7034607f40aa81ef038e004c04183cb067a0434085810f002e03ac24a83630256006a00ec15500be093c11b4017836218ea004c0290b020024010802903ca005c0f782350a66191c12c8073007a19d42828046802f00a40f28017005e00a432b802305ee005c0048029004207940c6801d059200c432380390cc219d417880db02d20a9a018c18d08aa056c0bb81eb0091008e00b802903ca008c017c04b0cad008e01081e50052002400b80230062195c164802f003a018401c81708063195c010815b02ee07ac0ed81450c8d008e297804b01ad005e00480290042079400b85330cae09a41118233004606ac0d481f3036e1922011c3b10d7a02543234017801200a401080170a66008c018805303e60a243314053836e04f41d98661053e0392018c64b05e21912011c53300a601640f986630c9206dc15083a90732071200bc031001200a40f285330042068c00b805d0c8619540db802308f501760d1801704aa05dc024c66b03b611bc3234031801200a40f28021009214cc082805d006101860bc80c480bb07cc3374059806214ca029c6750576066a024c049030a14bc01e86428093068c00b85330cc200c417386708063051c1508399027a191a004c00900f600c201cc07f0c55005e0f5815b0c990026018800900ba002400b80290062092405d80208013005c018802903ca0084369823303de062429980390332101c056866b076206ec067815902ea0dc4004806101f100e636980390ce20b8c023c0530ce500e6102806a802f079401480310072011c31580490cae005c08e80eb0372007413482c905b6075c0fb815f0152087419f825302f5012632d801d04d20b2416d81d703ee057c11d80a8808f00e4082814707960f7c1f286b5072218ac0dc82810232030201cc1850cad00d6021862a806308d4014c035006207940108029005a00e404280a30b0a03a417782f3012100e6051803d04bd00a6014807b007100d6014803903ca00c401080b1031e007401a8049008e09a4153822104460894119851f010e016412f408785e6022c2c34039805a00c601481e5004203b4018821f010e0b1405d8083007200cc02b805303b100e602b82c500721b4c11986cd05de043c071808e8073014c0ec81cf0bfe14ac2e982c101d100c601480ed03ca008401c807b0062015c04985e905e60b0c29a80e90d01024e292803d0b9900c600e803504d2012c111823300ae01e4018408f80a617f203cc2f3020617d2018c0570bfe014c0ec8030807300a407681e50042015c0418079007201e40c782a70b7216b429082b905e603a203cc0470b5d01ce0db8399075a084c0d2404b809205aa01cc1850c6200f42964029807200a402581e5004202c403982e90422015c0418079011d0246029859a811f0b14174811507b60f84356839f017e03342b7814b02a2044407780aa80f31b4c0198233026a17d2039c0570ad900e601080390052087c04782c505d202ea035c2330d9901760298138808b0bcc3014039809602d201bc5e5006307cc21a8450805300b4010802900ae017c01881ef019204542d882c50b9e149c0db822b047a077c0ee8037071e02fc066820b0bdd00de0db839906e60eb41e181a50302025c049823304f602e4035839d0a2e14641b0403180be015c02585e08053008402581e500f20624014805700be03242f08407058a07bc08a8039012200c41c786d9018202fc07380cd04161562018c379078601cc04982750a8a011401880368073045401c838f0362030201cc32503de0de41e18073012609d401b8557008a14da01bc039006e03c4052404b83ca008402e80ed04d2061400e821f011e0ba402b85d1009617ec2fc8529058606dc36c8059022d02561348335012d024628d853900630b0c018405d83ca03b40c28017011e045410f805d058600c40cb408f80ae17da043c2c502e501fe1618674807703cc0f980e30356021c01d407583e603cc0be828080db0b8c2e44059857203a2028c2f505d205740b180a10d3d00c603f80e70d91005e134804906f600c400b402f8b761912016c05f03c500a602f81e88043008407f86508043008407f866101fe0682012c03304ce00bc1ea401b85ea086a00cc2c50082067c11283c504da0882005c00b0032006c2eb80148033002c01080590ca20164315800b031e1aec014829f00b20064016807507e200cc066805103a2188403682470322039c06f83750786191c0f08025039501b61a4806c80eb002c0148059005a03dc337818f0d76153414f807503da0034323407580f601b633982e30ce1019e2a882e30a9d00a602c862b0016063c35d8059003200b4162802907e200cc066862107120642014c02d0016063c35d805901ee019c162802880cf)) (q (ReplayFast.packedGroup 5 0x164400c8542801f0204007806f0a7d003e2c8857504ca14f2004c0810b0e15cc179813f0d720022006c0070006003c17985948013048429d4007800e000c2c04007800a09c4002800900d2000c0008005027e16143688225030a1ae404f80070aee010429f4007813e162c2ba858f0a7a067c0964005800601f4016800380020024010820d000a191c3158003002a195c0f7800d0a9a1ae40f840038c56000c0bf854d0372001c33782c9002200e433a819f07760ebc03b866b00ca04141324011830a07c2003c28100ea059c1cb8395036a0f9c3568287018202f409780d0800b08340048021000a0bcc02d80570106042c08781d10d72004c35c803300221b4c003823301c6156a009c641000e1572008c03300d20752002c20d00420004007800500b6015c04181d10d7200440198201002607bc2d9800d0a8d004e31c855504ca1a52008c1c90021001600286330026016c04181d100661ae434381210aa5004e319868500b6074435c81270aa500462fa85e3037a151a007c08302d605fc02b85b3007e09042a3400584c21a02000c0010b020044007800100420014127801300f6195c082807b0d7200cc369826b046602b40b083990696019c06f862a80270a7c009834903fe005c1e5812b00850016008800f053e00040048021049e006c35c807b0cae001408286d304d605840b78034800b062400282cd054d001600286d3046603740ed823f00e1006e12786610056195a00bc2850c5100460e8800f0002004402a807b0b8e009c036401380c202840e9400f802600040108017001e005405d8656801f0f2c00a801b03de003a00dc3df0d6a013c3134017849e004e008801303a20004010801500aa02ec2df401584b2195a009c00100220084009817f004a00e400b80b7002a181a00bc001007206cc0dc8015829211fa009c14707be1ad40bf8013016e183414086068027004c0d981b90502097433c401380aa1b8c119862b00761712008c001035d003e10a86608003004c008800f000201ec1168257002a00cc135834b02c100561168257004a0052000c0110026007400086b9038e023400b40018022004c0c4807b003a1ae412780010a7a16342ba811501ce050c200400f8022004c00f829f05d2006c35c807b0a8215ec0078256803f007c0088013003a1ae404c801780f604941ed86ad002d007e0088013003e0ba400e824f00f6163200fc0110026007435c824f00f614f42ba858b00c6163200ec0110037016c0df401781120302008c0130042004400b801b05d201ec02b80830066011200dc1c7010600cc100833c802f00840088013002e0bbc174805b03a2) (ReplayFast.packedGroup 0 0x580f7000616040038005000600040068009027e1ae400782f30afa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11424 : (runProg 5 (evenMask 217) (s11424,get4 s11424 0) p11424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h82 h83 h85 h89 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s11424 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R u48 Z2039 48),Z3869,(R Z7290 u74 74)⟩,⟨(R u9 Z624 9),(R u48 Z2411 48),Z5303,(R (R Z7743 u54 54) u118 118)⟩,⟨(R u32 Z1209 32),(R Z2970 u50 50),(R Z6502 u89 89),(R u32 Z1209 32)⟩,⟨(R u96 Z1650 96),Z3434,(R (R (R Z7123 u54 54) u89 89) u118 118),(R u96 Z1650 96)⟩⟩,⟨⟨Z263,(R (R Z2134 u73 73) u121 121),Z4774,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118)⟩,⟨Z739,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z5543,Z7829⟩,⟨Z1360,Z3103,(R (R Z6752 u74 74) u85 85),Z1360⟩,⟨(R Z1763 u66 66),Z3615,(R (R (R Z7197 u54 54) u74 74) u118 118),(R Z1763 u66 66)⟩⟩,⟨⟨(R Z348 u67 67),(R u75 Z2230 75),Z4939,(R (R (R Z7681 u54 54) u85 85) u118 118)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u49 Z2698 49),Z5994,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1458 96),(R (R Z3208 u110 110) u118 118),Z6898,(R u96 Z1458 96)⟩,⟨Z1860,Z3665,(R (R Z7241 u74 74) u89 89),Z1860⟩⟩,⟨⟨(R u9 Z462 9),Z2312,Z5145,(R (R (R Z7713 u54 54) u89 89) u118 118)⟩,⟨(R (R Z1067 u5 5) u17 17),(R Z2892 u118 118),(R (R Z6188 u74 74) u85 85),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1549 96),(R u112 (R u96 Z3310 96) 112),(R (R Z7041 u74 74) u85 85),(R u96 Z1549 96)⟩,⟨Z1931,Z3771,(R Z7265 u74 74),Z1931⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u112 Z2061 112),Z3881,(R (R (R Z7429 u54 54) u85 85) u118 118)⟩,⟨(R u9 Z631 9),(R u112 Z2431 112),Z5345,Z7775⟩,⟨(R u96 Z1244 96),Z2988,Z6546,(R u96 Z1244 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3488,(R (R Z7147 u54 54) u118 118),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z295 u66 66),Z2150,Z4803,(R (R Z7636 u85 85) u89 89)⟩,⟨Z774,(R u113 Z2550 113),Z5727,(R (R Z7845 u54 54) u118 118)⟩,⟨(R u83 Z1404 83),Z3109,(R (R (R Z6759 u54 54) u74 74) u118 118),(R u83 Z1404 83)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3632,(R (R (R (R Z7210 u54 54) u74 74) u82 82) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z378,(R u48 Z2255 48),Z5062,(R Z7693 u89 89)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u113 Z2719 113),(R Z6034 u74 74),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1483,Z3235,(R (R Z6941 u54 54) u118 118),Z1483⟩,⟨(R (R Z1894 u5 5) u33 33),Z3716,(R (R Z7246 u74 74) u89 89),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z2339,Z5184,(R Z7717 u89 89)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R u49 Z2902 49),(R Z6206 u74 74),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u32 Z1582 32),Z3333,(R Z7046 u74 74),(R u32 Z1582 32)⟩,⟨(R (R Z1974 u110 110) u118 118),Z3823,(R Z7271 u74 74),(R (R Z1974 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u9 Z2087 9),Z4751,(R Z7442 u89 89)⟩,⟨(R Z666 u73 73),(R u48 Z2471 48),Z5440,(R (R Z7808 u54 54) u118 118)⟩,⟨(R Z1276 u17 17),Z3044,Z6606,(R Z1276 u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3496,Z7151,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z309,(R (R Z2188 u74 74) u110 110),Z4854,(R Z7644 u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2648,Z5745,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1425 32),Z3133,(R Z6832 u89 89),(R u32 Z1425 32)⟩,⟨Z1818,Z3642,(R (R Z7231 u74 74) u85 85),Z1818⟩⟩,⟨⟨Z385,(R u112 Z2273 112),Z5072,(R (R (R Z7700 u54 54) u89 89) u118 118)⟩,⟨(R Z1014 u19 19),(R Z2810 u51 51),Z6070,(R Z1014 u19 19)⟩,⟨Z1502,Z3262,(R Z6990 u89 89),Z1502⟩,⟨Z1918,Z3759,(R (R (R Z7252 u54 54) u74 74) u118 118),Z1918⟩⟩,⟨⟨(R Z588 u11 11),(R Z2345 u110 110),Z5260,(R (R (R Z7724 u54 54) u89 89) u118 118)⟩,⟨Z1162,(R u49 Z2910 49),(R Z6222 u74 74),Z1162⟩,⟨(R u96 Z1606 96),Z3351,(R (R (R Z7090 u54 54) u82 82) u118 118),(R u96 Z1606 96)⟩,⟨Z1993,Z3842,(R Z7277 u74 74),Z1993⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u9 Z2102 9),Z4760,(R (R Z7482 u54 54) u118 118)⟩,⟨Z678,(R u112 Z2483 112),Z5491,Z7816⟩,⟨Z1327,(R (R Z3051 u115 115) u121 121),Z6647,Z1327⟩,⟨Z1755,Z3521,Z7171,Z1755⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z2217,Z4910,(R (R (R Z7662 u54 54) u85 85) u118 118)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2681,Z5954,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1445 96),Z3165,Z6868,(R u96 Z1445 96)⟩,⟨Z1824,Z3649,(R (R Z7237 u74 74) u85 85),Z1824⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u112 Z2287 112),Z5107,(R Z7708 u89 89)⟩,⟨(R u83 Z1024 83),(R Z2864 u54 54),Z6138,(R u83 Z1024 83)⟩,⟨(R u32 Z1531 32),(R u48 (R u32 Z3284 32) 48),Z7020,(R u32 Z1531 32)⟩,⟨Z1923,Z3764,(R (R (R Z7260 u54 54) u74 74) u118 118),Z1923⟩⟩,⟨⟨Z618,(R u48 Z2364 48),Z5266,(R Z7729 u89 89)⟩,⟨(R u83 Z1191 83),Z2958,(R (R Z6330 u54 54) u118 118),(R u83 Z1191 83)⟩,⟨(R u96 Z1643 96),Z3388,(R Z7114 u85 85),(R u96 Z1643 96)⟩,⟨Z2024,Z3862,(R (R (R Z7285 u54 54) u74 74) u118 118),Z2024⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u48 Z2048 48),Z3874,(R Z7291 u74 74)⟩,⟨(R u9 Z625 9),(R u112 Z2428 112),Z5304,(R (R Z7749 u54 54) u118 118)⟩,⟨(R u32 Z1218 32),Z2984,(R (R (R Z6514 u54 54) u89 89) u118 118),(R u32 Z1218 32)⟩,⟨(R u96 Z1653 96),Z3437,(R Z7125 u89 89),(R u96 Z1653 96)⟩⟩,⟨⟨Z267,(R (R Z2135 u73 73) u121 121),Z4775,(R (R (R Z7547 u54 54) u82 82) u118 118)⟩,⟨Z740,(R u113 Z2507 113),Z5603,Z7830⟩,⟨(R u83 (R u75 Z1394 75) 83),Z3104,(R (R Z6753 u74 74) u89 89),(R u83 (R u75 Z1394 75) 83)⟩,⟨Z1765,Z3618,(R Z7199 u74 74),Z1765⟩⟩,⟨⟨(R Z352 u67 67),(R u75 Z2231 75),Z5007,(R Z7689 u89 89)⟩,⟨(R u83 Z967 83),(R u49 Z2699 49),Z5998,(R u83 Z967 83)⟩,⟨Z1466,(R (R Z3210 u110 110) u118 118),Z6900,Z1466⟩,⟨Z1865,Z3668,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z1865⟩⟩,⟨⟨Z472,Z2315,Z5146,(R Z7714 u89 89)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u49 Z2895 49),(R (R Z6190 u74 74) u89 89),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1559 96),Z3322,(R (R Z7042 u74 74) u89 89),(R u96 Z1559 96)⟩,⟨Z1951,Z3773,(R (R (R Z7267 u54 54) u74 74) u118 118),Z1951⟩⟩⟩,⟨⟨⟨Z184,(R u112 Z2067 112),Z3885,(R (R (R Z7439 u54 54) u89 89) u118 118)⟩,⟨Z634,(R u112 Z2432 112),Z5368,(R (R Z7777 u54 54) u118 118)⟩,⟨(R u9 Z1264 9),Z2999,Z6570,(R u9 Z1264 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3489,Z7148,(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z296 u66 66),Z2158,Z4805,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118)⟩,⟨Z777,(R u113 Z2551 113),Z5733,Z7852⟩,⟨(R u83 (R u75 Z1406 75) 83),Z3115,(R Z6760 u74 74),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3633,(R (R (R Z7227 u74 74) u85 85) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z379,(R u48 Z2260 48),Z5065,(R Z7696 u89 89)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u113 Z2724 113),Z6062,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1484,Z3248,(R Z6984 u89 89),Z1484⟩,⟨(R (R Z1896 u5 5) u33 33),Z3741,(R (R Z7247 u74 74) u89 89),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z2340,Z5185,(R (R (R Z7718 u54 54) u89 89) u118 118)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R u49 Z2904 49),(R (R (R Z6213 u54 54) u74 74) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1599 96),Z3335,(R (R (R Z7048 u54 54) u74 74) u118 118),(R u96 Z1599 96)⟩,⟨Z1977,Z3829,(R (R (R Z7273 u54 54) u74 74) u118 118),Z1977⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u9 Z2093 9),Z4754,(R Z7443 u89 89)⟩,⟨(R Z667 u73 73),(R u112 Z2473 112),Z5441,(R (R Z7809 u54 54) u118 118)⟩,⟨Z1315,(R (R Z3046 u115 115) u121 121),Z6614,Z1315⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3515,(R (R Z7153 u54 54) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z310,Z2189,Z4859,(R (R (R Z7647 u54 54) u85 85) u118 118)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2669,Z5746,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1430 32),Z3145,(R (R (R Z6834 u54 54) u89 89) u118 118),(R u32 Z1430 32)⟩,⟨Z1820,Z3644,(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118),Z1820⟩⟩,⟨⟨Z403,(R u112 Z2274 112),Z5075,(R Z7701 u89 89)⟩,⟨(R u83 Z1021 83),Z2821,(R Z6102 u74 74),(R u83 Z1021 83)⟩,⟨Z1508,(R u48 (R u32 Z3274 32) 48),(R (R Z6996 u54 54) u118 118),Z1508⟩,⟨Z1919,Z3760,(R Z7253 u74 74),Z1919⟩⟩,⟨⟨(R Z590 u11 11),(R u48 Z2349 48),Z5263,(R (R (R Z7725 u54 54) u89 89) u118 118)⟩,⟨Z1164,(R u49 Z2911 49),(R Z6226 u74 74),Z1164⟩,⟨(R u32 Z1629 32),Z3357,(R Z7108 u85 85),(R u32 Z1629 32)⟩,⟨Z1996,Z3854,(R (R (R Z7278 u54 54) u74 74) u118 118),Z1996⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2110,Z4763,Z7487⟩,⟨Z705,(R u112 Z2485 112),Z5492,(R (R Z7823 u54 54) u118 118)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z3075,Z6724,(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z1760 u66 66),Z3524,Z7172,(R Z1760 u66 66)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u75 Z2219 75),Z4916,(R (R (R Z7668 u54 54) u85 85) u118 118)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u49 Z2692 49),Z5958,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1446 96),Z3181,Z6891,(R u96 Z1446 96)⟩,⟨Z1828,Z3651,(R (R Z7238 u74 74) u89 89),Z1828⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z2295,Z5140,(R Z7709 u89 89)⟩,⟨(R u83 Z1025 83),Z2865,(R (R Z6150 u54 54) u118 118),(R u83 Z1025 83)⟩,⟨(R u32 Z1533 32),(R u112 (R u96 Z3300 96) 112),(R (R Z7027 u54 54) u118 118),(R u32 Z1533 32)⟩,⟨Z1924,Z3765,(R Z7261 u74 74),Z1924⟩⟩,⟨⟨(R u9 Z619 9),(R u48 Z2402 48),Z5267,(R Z7730 u89 89)⟩,⟨(R u83 Z1192 83),Z2959,(R Z6370 u82 82),(R u83 Z1192 83)⟩,⟨(R u96 Z1646 96),Z3394,(R Z7115 u85 85),(R u96 Z1646 96)⟩,⟨Z2025,Z3863,(R (R (R Z7286 u54 54) u74 74) u118 118),Z2025⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u48 Z2050 48),Z3875,(R Z7292 u74 74)⟩,⟨Z628,(R u112 Z2429 112),Z5305,(R (R Z7759 u54 54) u118 118)⟩,⟨(R u32 Z1221 32),Z2985,(R (R (R Z6516 u54 54) u89 89) u118 118),(R u32 Z1221 32)⟩,⟨(R u96 Z1655 96),Z3439,(R (R Z7132 u54 54) u118 118),(R u96 Z1655 96)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z2136,Z4779,(R (R Z7634 u85 85) u89 89)⟩,⟨(R Z747 u11 11),(R u113 Z2509 113),Z5658,Z7831⟩,⟨(R u75 Z1396 75),Z3105,(R Z6756 u74 74),(R u75 Z1396 75)⟩,⟨(R (R Z1787 u3 3) u33 33),Z3619,(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨Z354,(R u75 Z2234 75),Z5012,(R Z7690 u89 89)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u49 Z2700 49),Z6006,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1476,Z3222,(R Z6910 u74 74),Z1476⟩,⟨Z1866,Z3670,(R (R Z7244 u74 74) u89 89),Z1866⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z2318,Z5147,(R Z7715 u89 89)⟩,⟨Z1095,(R u49 Z2898 49),(R Z6198 u74 74),Z1095⟩,⟨(R u32 Z1578 32),Z3326,(R Z7043 u74 74),(R u32 Z1578 32)⟩,⟨Z1957,Z3774,(R Z7268 u74 74),Z1957⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2071 112),Z3886,(R Z7440 u89 89)⟩,⟨(R u9 Z637 9),(R u112 Z2433 112),Z5373,Z7796⟩,⟨(R u9 Z1270 9),Z3031,Z6578,(R u9 Z1270 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3491,Z7149,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨Z300,Z2164,Z4816,(R (R Z7639 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u113 Z2556 113),Z5743,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1419 32),Z3121,(R Z6821 u85 85),(R u32 Z1419 32)⟩,⟨(R (R Z1815 u67 67) u115 115),Z3639,(R (R Z7228 u74 74) u85 85),(R (R Z1815 u67 67) u115 115)⟩⟩,⟨⟨Z380,(R u48 Z2261 48),Z5068,(R Z7697 u89 89)⟩,⟨Z989,(R (R Z2731 u85 85) u118 118),Z6064,Z989⟩,⟨Z1485,Z3260,(R (R (R Z6987 u54 54) u89 89) u118 118),Z1485⟩,⟨(R (R Z1897 u5 5) u33 33),Z3756,(R Z7249 u74 74),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z2341,Z5186,(R Z7719 u89 89)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R u49 Z2907 49),(R (R (R Z6215 u54 54) u74 74) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u96 Z1600 96),Z3337,(R Z7050 u74 74),(R u96 Z1600 96)⟩,⟨Z1989,Z3831,(R Z7275 u74 74),Z1989⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u9 Z2096 9),Z4757,(R (R Z7469 u54 54) u118 118)⟩,⟨(R Z670 u73 73),(R u112 Z2474 112),Z5446,(R (R Z7811 u54 54) u118 118)⟩,⟨Z1316,(R (R Z3047 u115 115) u121 121),Z6618,Z1316⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3517,(R (R Z7166 u54 54) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z320,Z2203,Z4860,(R Z7652 u85 85)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2672,Z5753,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1432 32),(R Z3152 u121 121),(R (R Z6858 u54 54) u118 118),(R u32 Z1432 32)⟩,⟨Z1821,Z3645,(R (R Z7234 u74 74) u85 85),Z1821⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R u112 Z2279 112),Z5092,(R Z7705 u89 89)⟩,⟨(R u83 Z1022 83),Z2822,Z6130,(R u83 Z1022 83)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R (R Z7011 u54 54) u118 118),(R (R Z1513 u85 85) u89 89)⟩,⟨Z1920,Z3762,(R Z7257 u74 74),Z1920⟩⟩,⟨⟨Z591,(R u48 Z2350 48),Z5264,(R (R (R Z7726 u54 54) u89 89) u118 118)⟩,⟨(R u83 Z1180 83),(R u49 Z2913 49),(R Z6230 u74 74),(R u83 Z1180 83)⟩,⟨(R u32 Z1631 32),Z3378,(R Z7110 u85 85),(R u32 Z1631 32)⟩,⟨Z2006,Z3860,(R (R (R Z7283 u54 54) u74 74) u118 118),Z2006⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z2130 u121 121),Z4769,Z7488⟩,⟨(R (R Z723 u74 74) u110 110),(R u112 (R Z2487 u110 110) 112),Z5506,(R (R Z7825 u54 54) u118 118)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z3077,(R Z6731 u74 74),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z1761 u66 66),Z3525,(R (R Z7191 u74 74) u89 89),(R Z1761 u66 66)⟩⟩,⟨⟨Z329,(R u75 Z2225 75),Z4926,(R Z7671 u85 85)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u49 Z2693 49),(R Z5962 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1456 96),(R Z3182 u54 54),Z6893,(R u96 Z1456 96)⟩,⟨Z1834,Z3661,(R (R Z7239 u74 74) u89 89),Z1834⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z2305,Z5143,(R Z7710 u89 89)⟩,⟨(R Z1041 u82 82),(R Z2866 u54 54),(R Z6174 u74 74),(R Z1041 u82 82)⟩,⟨(R u32 Z1535 32),(R u112 (R u96 Z3306 96) 112),(R (R Z7030 u54 54) u118 118),(R u32 Z1535 32)⟩,⟨Z1925,Z3767,(R Z7263 u74 74),Z1925⟩⟩,⟨⟨Z621,(R u48 Z2405 48),Z5268,(R Z7731 u89 89)⟩,⟨(R u83 Z1193 83),Z2962,(R (R (R Z6382 u54 54) u82 82) u118 118),(R u83 Z1193 83)⟩,⟨(R u96 Z1648 96),Z3397,(R Z7117 u85 85),(R u96 Z1648 96)⟩,⟨Z2026,Z3866,(R Z7288 u74 74),Z2026⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u112 Z2058 112),Z3880,(R (R Z7423 u85 85) u89 89)⟩,⟨(R u9 Z630 9),(R u112 Z2430 112),Z5306,(R (R Z7762 u54 54) u118 118)⟩,⟨(R u96 Z1235 96),Z2986,Z6534,(R u96 Z1235 96)⟩,⟨(R u96 Z1658 96),Z3467,Z7136,(R u96 Z1658 96)⟩⟩,⟨⟨Z277,Z2145,Z4799,(R (R Z7635 u85 85) u89 89)⟩,⟨(R u75 Z761 75),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z5712,Z7832⟩,⟨(R u83 (R u75 Z1403 75) 83),Z3108,(R Z6757 u74 74),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3620,(R (R Z7208 u74 74) u82 82),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z377,(R u48 Z2243 48),Z5058,(R (R (R Z7692 u54 54) u89 89) u118 118)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u113 Z2718 113),Z6030,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1482,Z3234,(R (R (R Z6912 u54 54) u74 74) u118 118),Z1482⟩,⟨Z1871,Z3708,(R (R Z7245 u74 74) u89 89),Z1871⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z2338,Z5183,(R Z7716 u89 89)⟩,⟨Z1101,(R u49 Z2901 49),(R Z6202 u74 74),Z1101⟩,⟨(R u32 Z1580 32),Z3328,(R Z7045 u74 74),(R u32 Z1580 32)⟩,⟨(R Z1972 u110 110),Z3820,(R Z7269 u74 74),(R Z1972 u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z2084,Z4536,(R Z7441 u89 89)⟩,⟨(R Z665 u73 73),(R u112 Z2434 112),Z5436,(R (R Z7798 u54 54) u118 118)⟩,⟨(R u9 Z1273 9),Z3032,Z6586,(R u9 Z1273 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3495,Z7150,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z308,Z2170,Z4817,(R (R Z7642 u85 85) u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2628,Z5744,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1424 32),Z3131,(R Z6831 u89 89),(R u32 Z1424 32)⟩,⟨(R (R Z1817 u67 67) u115 115),Z3641,(R (R Z7230 u74 74) u85 85),(R (R Z1817 u67 67) u115 115)⟩⟩,⟨⟨Z382,(R u112 Z2269 112),Z5071,(R Z7698 u89 89)⟩,⟨Z1005,Z2787,Z6066,Z1005⟩,⟨Z1486,Z3261,(R Z6989 u89 89),Z1486⟩,⟨Z1906,Z3758,(R Z7250 u74 74),Z1906⟩⟩,⟨⟨Z565,(R Z2342 u110 110),Z5225,(R (R (R Z7723 u54 54) u89 89) u118 118)⟩,⟨Z1148,(R u49 Z2908 49),(R (R (R Z6216 u54 54) u74 74) u118 118),Z1148⟩,⟨(R u96 Z1605 96),Z3339,(R Z7052 u74 74),(R u96 Z1605 96)⟩,⟨Z1990,Z3832,(R Z7276 u74 74),Z1990⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u9 Z2099 9),Z4758,(R (R Z7480 u54 54) u118 118)⟩,⟨Z676,(R u112 Z2476 112),Z5459,Z7815⟩,⟨Z1317,(R (R Z3049 u115 115) u121 121),Z6645,Z1317⟩,⟨Z1752,Z3519,Z7170,Z1752⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z2212 u11 11),Z4868,(R Z7659 u85 85)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2674,Z5951,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1444 96),(R Z3157 u121 121),(R (R Z6864 u54 54) u118 118),(R u96 Z1444 96)⟩,⟨Z1822,Z3647,(R (R Z7236 u74 74) u85 85),Z1822⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u112 Z2280 112),Z5104,(R (R (R Z7707 u54 54) u89 89) u118 118)⟩,⟨(R u83 Z1023 83),Z2823,Z6134,(R u83 Z1023 83)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R (R Z7017 u54 54) u118 118),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1922,Z3763,(R Z7258 u74 74),Z1922⟩⟩,⟨⟨(R Z617 u74 74),(R u48 Z2361 48),Z5265,(R Z7727 u89 89)⟩,⟨Z1184,Z2946,(R Z6306 u89 89),Z1184⟩,⟨(R u32 Z1642 32),Z3385,(R (R (R Z7113 u54 54) u85 85) u118 118),(R u32 Z1642 32)⟩,⟨Z2017,Z3861,(R (R (R Z7284 u54 54) u74 74) u118 118),Z2017⟩⟩⟩,⟨⟨⟨Z262,(R (R Z2133 u73 73) u121 121),Z4773,(R (R Z7515 u82 82) u89 89)⟩,⟨Z738,(R u49 Z2499 49),Z5537,Z7827⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z3101,(R (R Z6743 u54 54) u118 118),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R Z1762 u66 66),Z3559,(R Z7195 u74 74),(R Z1762 u66 66)⟩⟩,⟨⟨(R Z347 u67 67),(R u75 Z2228 75),Z4932,(R (R (R Z7678 u54 54) u85 85) u118 118)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u49 Z2694 49),Z5990,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1457 96),(R (R Z3205 u110 110) u118 118),(R (R Z6896 u54 54) u118 118),(R u96 Z1457 96)⟩,⟨Z1857,Z3663,(R (R Z7240 u74 74) u89 89),Z1857⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z2311,Z5144,(R Z7711 u89 89)⟩,⟨(R (R Z1065 u5 5) u17 17),(R Z2890 u118 118),(R (R Z6186 u74 74) u85 85),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1548 96),(R u112 (R u96 Z3309 96) 112),(R Z7038 u74 74),(R u96 Z1548 96)⟩,⟨Z1929,Z3769,(R Z7264 u74 74),Z1929⟩⟩,⟨⟨Z622,(R u48 Z2410 48),Z5269,(R Z7732 u89 89)⟩,⟨(R Z1198 u85 85),Z2965,(R (R (R Z6474 u54 54) u85 85) u118 118),(R Z1198 u85 85)⟩,⟨(R u96 Z1649 96),Z3399,(R Z7121 u89 89),(R u96 Z1649 96)⟩,⟨Z2029,Z3868,(R Z7289 u74 74),Z2029⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11424 ok11424)
